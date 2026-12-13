module

public import Dulac.Algebra.Calculus

@[expose] public section

/-!
# Uniform neighbourhoods for translations of logarithmic coordinates

The new boundaries handle a bounded real translation. A small
complex perturbation consumes only angular margin. Neither the
winding parameters nor the weights change.
-/

noncomputable section

open Filter Topology
open scoped NNReal

namespace Dulac.Algebra

variable {n : ℕ}

theorem mass_single (i : Fin n) (x : Point n) : mass (Pi.single i 1) x = x i := by
  rw [mass, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

theorem linearSum_single (i : Fin n) (x : CPoint n) : linearSum (Pi.single i 1) x = x i := by
  apply Complex.ext <;> simp [linearSum_re, linearSum_im, mass_single, re, im]

theorem liftPower_translate (α : Exponent n) (T e : CPoint n) :
    liftPower α (T + e) = liftPower α e * liftPower α T := by
  rw [liftPower_exp, liftPower_exp, liftPower_exp, ← Complex.exp_add]
  congr 1
  simp [linearSum, smul_add, Finset.sum_add_distrib, add_comm]

def PowerMap.translate (G : Grids n) (e : CPoint n) : PowerMap G G where
  map T := T + e
  analytic _ := analyticAt_id.add analyticAt_const
  expo := id
  scale α := liftPower α.val e
  action α T := liftPower_translate α.val T e

namespace Region

structure Translation (A B : Region n) (e : CPoint n) : Prop where
  common : Set.MapsTo (· + e) B.common A.common
  summand : ∀ l, Set.MapsTo (· + e) (B.summand l) (A.summand l)
  core : ∀ l, Set.MapsTo (· + e) (B.productCore l) (A.productCore l)

variable (A : Region n)

def translated (b : Point n) : Region n where
  core i :=
    { L := max ((A.core i).L + ‖b‖ + 2) (threshold (A.core i).κ (‖b‖ + 1))
      κ := (A.core i).κ
      pos := (A.core i).pos
      lt := (show (A.core i).κ < (A.core i).L + ‖b‖ + 2 by
        linarith [(A.core i).lt, norm_nonneg b]).trans_le (le_max_left _ _) }
  weights := A.weights
  θ := (A.θ + Real.pi / 2) / 2
  angle_pos := by linarith [A.angle_pos, Real.pi_pos]

theorem translated_wide (hw : Real.pi / 2 < A.θ) (b : Point n) :
    Real.pi / 2 < (A.translated b).θ := by
  change Real.pi / 2 < (A.θ + Real.pi / 2) / 2
  linarith

theorem angle_add_im (k : Exponent n) (T e : CPoint n) :
    angle k (im (T + e)) ≤ angle k (im T) + angle k (im e) := by
  rw [angle, angle, angle, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (k i).property

private theorem translated_margin (b : Point n) (e : CPoint n) (he : ∀ i, ‖e i‖ ≤ ‖b‖ + 1)
    {T : CPoint n} (hT : T ∈ (A.translated b).base) (i : Fin n) :
    (T + e) i ∈ (A.core i).domain ∧ (A.translated b).margin T i ≤ A.margin (T + e) i := by
  let B := A.translated b
  let m : Exponent n := Pi.single i 1
  have hm : ∃ j, 0 < m j := ⟨i, by simp [m]⟩
  have hk : ∀ j, 0 < m j → (A.core i).κ ≤ (m j : ℝ) * (B.core j).κ := by
    intro j hj
    by_cases h : j = i
    · simp [h, m, B, translated]
    · simp [m, Pi.single_eq_of_ne h] at hj
  have hsize : threshold (A.core i).κ (‖b‖ + 1) ≤ mass m B.boundaries := by
    rw [mass_single]; exact le_max_right _ _
  obtain ⟨hmem, hlow⟩ := transport_height m hm (A.core i).pos B hk hsize hT (he i)
  rw [linearSum_single] at hmem hlow
  rw [mass_single] at hlow
  have hb : (A.core i).L + ‖b‖ + 2 ≤ (B.core i).L := le_max_left _ _
  have h : B.margin T i ≤ A.margin (T + e) i := by
    change B.heights T i - (B.core i).L ≤ height (A.core i).κ (T i + e i) - (A.core i).L
    linarith
  exact ⟨(core_iff_height _ _).mpr ⟨hmem, sub_pos.mp ((B.margin_pos hT i).trans_le h)⟩, h⟩

theorem translation_of_bounds (b : Point n) {e : CPoint n} (he : ∀ i, ‖e i‖ ≤ ‖b‖ + 1)
    (ha : ∀ k ∈ A.weights, (A.translated b).θ + angle k (im e) ≤ A.θ) :
    Translation A (A.translated b) e := by
  let B := A.translated b
  have hbase {T : CPoint n} (hT : T ∈ B.base) : T + e ∈ A.base :=
    fun i => (A.translated_margin b e he hT i).1
  have hangle {T : CPoint n} {k : Exponent n} (hk : k ∈ A.weights) (hT : angle k (im T) < B.θ) :
      angle k (im (T + e)) < A.θ :=
    ((angle_add_im k T e).trans_lt (add_lt_add_left hT _)).trans_le (ha k hk)
  refine ⟨fun _ hT => ⟨hbase hT.1, fun k hk => hangle hk (hT.2 k hk)⟩, ?_, ?_⟩
  · intro l T hT
    refine ⟨hbase hT.1, fun k hk => ?_⟩
    refine (hT.2 k hk).imp (hangle hk) fun h => h.trans_le ?_
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (A.translated_margin b e he hT.1 i).2 (k i).property
  · intro l T hT i
    obtain ⟨hmem, hle⟩ := A.translated_margin b e he (B.productCore_subset_base l hT) i
    refine (core_iff_height _ _).mpr ⟨((core_iff_height _ _).mp hmem).1, ?_⟩
    have hm : (A.coreOrder i : ℝ) * logIndex l < B.margin T i :=
      lt_sub_iff_add_lt'.mpr ((core_iff_height _ _).mp (hT i)).2
    exact lt_sub_iff_add_lt'.mp (hm.trans_le hle)

theorem eventually_translation (hw : Real.pi / 2 < A.θ) (b : Point n) :
    ∀ᶠ e in 𝓝 (ofR b), Translation A (A.translated b) e := by
  have he : ∀ᶠ e in 𝓝 (ofR b), ∀ i, ‖e i‖ < ‖b‖ + 1 := by
    refine eventually_all.mpr fun i => (continuous_apply i).norm.continuousAt (gt_mem_nhds ?_)
    simpa [ofR] using (norm_le_pi_norm b i).trans_lt (lt_add_one ‖b‖)
  have ha : ∀ᶠ e in 𝓝 (ofR b), ∀ k ∈ A.weights, (A.translated b).θ + angle k (im e) < A.θ := by
    refine (eventually_all_finset A.weights).mpr fun k _ => ?_
    have h : Continuous (fun e : CPoint n => (A.translated b).θ + angle k (im e)) :=
      continuous_const.add ((continuous_angle k).comp continuous_im)
    refine h.continuousAt (gt_mem_nhds ?_)
    simpa [translated, angle, im, ofR] using (show (A.θ + Real.pi / 2) / 2 < A.θ by linarith)
  filter_upwards [he, ha] with e he ha
  exact A.translation_of_bounds b (fun i => (he i).le) (fun k hk => (ha k hk).le)

end Region

theorem ChamberData.Matches.translated {A : Region n} {D : ChamberData n}
    (h : D.Matches A) (b : Point n) : D.Matches (A.translated b) := h

end Dulac.Algebra
