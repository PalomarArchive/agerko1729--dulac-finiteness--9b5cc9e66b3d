module

public import Dulac.Algebra.SummandDomains

@[expose] public section

/-!
# Transport of winding heights (Lemma 4.8)

All estimates are uniform on the base product and over an entire closed
disc of complex errors. The bound on total height is explicit.
-/

noncomputable section

open scoped NNReal

namespace Dulac.Algebra

variable {n : ℕ}

/-- A sufficient lower bound on the source row's weighted sum of target heights. -/
def threshold (κ B : ℝ) : ℝ := B + 1 + κ * (2 * B + 1)

private theorem height_of_comparison {κ B H V : ℝ} (hk : 0 < κ) (hb : 0 ≤ B)
    (hH : threshold κ B < H) (hV : 1 ≤ V) {z : ℂ}
    (hre : H + κ * Real.log V - B ≤ z.re) (hn : ‖z‖ ≤ (H + B) * V) :
    z ∈ rightRegion κ ∧ H - B - 1 < height κ z := by
  let u := H - B - 1
  have hu : κ * (2 * B + 1) < u := by unfold u; unfold threshold at hH; linarith
  have hak : κ < u := by linarith [mul_nonneg hk.le hb]
  have hpos := hk.trans hak
  have hh : 0 < H + B := by unfold u at hpos; linarith
  have hr : u < z.re := by
    unfold u
    linarith [mul_nonneg hk.le (Real.log_nonneg hV)]
  have hlog := Real.log_le_log ((hpos.trans hr).trans_le (Complex.re_le_norm z)) hn
  rw [Real.log_mul hh.ne' (zero_lt_one.trans_le hV).ne'] at hlog
  have hg := Real.log_le_sub_one_of_pos (div_pos hh hpos)
  rw [Real.log_div hh.ne' hpos.ne', ← div_self hpos.ne', ← sub_div] at hg
  have hg' : κ * (Real.log (H + B) - Real.log u) < 1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hg hk.le) ?_
    rw [← mul_div_assoc, div_lt_one hpos]
    unfold u at hu ⊢
    linarith
  have he : curve κ u < level κ z := by
    unfold curve level u at *
    linarith [mul_le_mul_of_nonneg_left hlog hk.le]
  have hz : z ∈ rightRegion κ :=
    ⟨hak.trans hr, (curve_strictMonoOn hk (Set.mem_Ici.mpr le_rfl) hak.le hak).trans he⟩
  obtain ⟨hp, _, heq⟩ := height_spec hk hz
  exact ⟨hz, ((curve_strictMonoOn hk).lt_iff_lt hak.le hp.le).1 (heq ▸ he)⟩

def mass (m : Exponent n) (h : Point n) : ℝ :=
  ∑ j, (m j : ℝ) * h j

def linearSum (m : Exponent n) (T : CPoint n) : ℂ :=
  ∑ j, (m j : ℝ) • T j

theorem linearSum_re (m : Exponent n) (T : CPoint n) :
    (linearSum m T).re = mass m (re T) := by
  simp [linearSum, mass, re]

theorem linearSum_im (m : Exponent n) (T : CPoint n) :
    (linearSum m T).im = mass m (im T) := by
  simp [linearSum, mass, im]

theorem mass_mono (m : Exponent n) {a b : Point n} (h : ∀ i, a i ≤ b i) :
    mass m a ≤ mass m b :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (m i).property

theorem mass_strict (m : Exponent n) (hp : ∃ j, 0 < m j) {a b : Point n}
    (h : ∀ i, a i < b i) : mass m a < mass m b := by
  obtain ⟨j, hj⟩ := hp
  exact Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (h i).le (m i).property)
    ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left (h j) (show 0 < (m j : ℝ) from hj)⟩

def Region.heights (A : Region n) (T : CPoint n) : Point n :=
  fun j => height (A.core j).κ (T j)

def Region.boundaries (A : Region n) : Point n := fun j => (A.core j).L

/-- (4.29), one row at a time. The size condition on the target
boundaries depends only on the parameters and the permitted error. -/
theorem transport_height (m : Exponent n) (hm : ∃ j, 0 < m j) {κ B : ℝ}
    (hk : 0 < κ) (A : Region n)
    (hκ : ∀ j, 0 < m j → κ ≤ (m j : ℝ) * (A.core j).κ)
    (hsize : threshold κ B ≤ mass m A.boundaries)
    {T : CPoint n} (hT : T ∈ A.base) {e : ℂ} (he : ‖e‖ ≤ B) :
    linearSum m T + e ∈ rightRegion κ ∧
      mass m (A.heights T) - B - 1 < height κ (linearSum m T + e) := by
  let H := A.heights T
  let v : Point n := fun j => ‖T j‖ / H j
  have hmem j := (core_iff_height _ _).mp (hT j)
  have hH j : 0 < H j := (A.core j).Lpos.trans (hmem j).2
  have hr j : (T j).re = H j + (A.core j).κ * Real.log (v j) :=
    (re_eq_height_add (A.core j).pos (hmem j).1).1
  have hv j : 1 ≤ v j := (re_eq_height_add (A.core j).pos (hmem j).1).2
  let s := Finset.univ.filter fun j => 0 < m j
  have hs : s.Nonempty := by
    obtain ⟨j, hj⟩ := hm
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  obtain ⟨a, ha, hmax⟩ := s.exists_max_image v hs
  have ha' := (Finset.mem_filter.mp ha).2
  have hb := (norm_nonneg e).trans he
  have hbig : threshold κ B < mass m H :=
    hsize.trans_lt (mass_strict m hm fun j => (hmem j).2)
  apply height_of_comparison hk hb hbig (hv a)
  · rw [Complex.add_re, linearSum_re]
    have hlog : κ * Real.log (v a) ≤
        ∑ j, (m j : ℝ) * ((A.core j).κ * Real.log (v j)) := calc
      _ ≤ (m a : ℝ) * ((A.core a).κ * Real.log (v a)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hκ a ha') (Real.log_nonneg (hv a))
      _ ≤ _ := Finset.single_le_sum (fun j _ => mul_nonneg (m j).property
        (mul_nonneg (A.core j).pos.le (Real.log_nonneg (hv j)))) (Finset.mem_univ _)
    have hre : mass m (re T) = mass m H +
        ∑ j, (m j : ℝ) * ((A.core j).κ * Real.log (v j)) := by
      simp only [mass, re, hr, mul_add, Finset.sum_add_distrib]
    rw [hre]
    have he' := (abs_le.mp ((Complex.abs_re_le_norm e).trans he)).1
    linarith
  · have hbound : ‖linearSum m T‖ ≤ mass m H * v a := by
      refine (norm_sum_le _ _).trans ?_
      rw [mass, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (m j : ℝ) from (m j).property), mul_assoc]
      by_cases hj : 0 < m j
      · apply mul_le_mul_of_nonneg_left _ (m j).property
        rw [mul_comm]
        exact (div_le_iff₀ (hH j)).mp (hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
      · have hj' : m j = 0 := le_antisymm (le_of_not_gt hj) zero_le
        simp [hj']
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add hbound (he.trans (le_mul_of_one_le_right hb (hv a))))

end Dulac.Algebra
