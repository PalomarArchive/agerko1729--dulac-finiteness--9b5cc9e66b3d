module

public import Dulac.Algebra.Pullback

@[expose] public section

/-!
# Choosing common target data (Proposition 4.9)

The extra coordinate weights are needed only in active coordinates. Both
those weights and the new winding parameters are fixed across directions.
Only the new boundaries depend on the old boundaries and the translation.
-/

noncomputable section

open scoped NNReal

namespace Dulac.Algebra

variable {m n : ℕ}

/-- A positive uniform bound for all ratios with positive denominator. -/
def ratioBound (M : Rows m n) (x : Exponent m) : ℝ≥0 :=
  Finset.univ.sup (fun p : Fin m × Fin n => x p.1 / M p.1 p.2) + 1

theorem ratioBound_pos (M : Rows m n) (x : Exponent m) : 0 < ratioBound M x :=
  add_pos_of_nonneg_of_pos zero_le zero_lt_one

theorem ratioBound_le {M : Rows m n} (x : Exponent m) {i : Fin m} {j : Fin n}
    (h : 0 < M i j) : x i ≤ M i j * ratioBound M x := by
  rw [mul_comm, ← div_le_iff₀ h]
  exact (Finset.le_sup (f := fun p : Fin m × Fin n => x p.1 / M p.1 p.2)
    (Finset.mem_univ (i, j))).trans (le_add_of_nonneg_right zero_le)

namespace Region

variable (A : Region m) (M : Rows m n)

def active : Finset (Fin n) :=
  Finset.univ.filter fun j => ∃ k ∈ A.weights, 0 < transfer M k j

def targetWeights : Finset (Exponent n) :=
  A.weights.image (transfer M) ∪ (A.active M).image (fun j => Pi.single j (ratioBound M A.coreOrder)⁻¹)

def targetκ : ℝ :=
  ratioBound M (fun i => ⟨(A.core i).κ, (A.core i).pos.le⟩)

theorem targetκ_pos : 0 < A.targetκ M :=
  ratioBound_pos M _

def targetL (b : Point m) : ℝ :=
  A.targetκ M + ratioBound M (fun i =>
    (max (threshold (A.core i).κ |b i|) ((A.core i).L + |b i| + 1)).toNNReal)

def target (b : Point m) : Region n where
  weights := A.targetWeights M
  θ := A.θ
  angle_pos := A.angle_pos
  core _ :=
    { L := A.targetL M b
      κ := A.targetκ M
      pos := A.targetκ_pos M
      lt := lt_add_of_pos_right _ (NNReal.coe_pos.mpr (ratioBound_pos M _)) }

theorem active_of_pos {i : Fin m} {j : Fin n}
    (hi : 0 < A.coreOrder i) (hj : 0 < M i j) : j ∈ A.active M := by
  obtain ⟨k, hk, hki⟩ := Finset.lt_sup_iff.mp hi
  have hkpos := inv_pos.mp hki
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hk, ?_⟩
  exact (mul_pos hkpos hj).trans_le (Finset.single_le_sum
    (f := fun a => k a * M a j) (fun _ _ => zero_le) (Finset.mem_univ i))

theorem order_active (b : Point m) {j : Fin n} (hj : j ∈ A.active M) :
    ratioBound M A.coreOrder ≤ (A.target M b).coreOrder j := by
  let k : Exponent n := Pi.single j (ratioBound M A.coreOrder)⁻¹
  have hk : k ∈ (A.target M b).weights :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
  have h : (k j)⁻¹ ≤ (A.target M b).coreOrder j := Finset.le_sup (f := fun k => (k j)⁻¹) hk
  simpa only [k, Pi.single_eq_same, inv_inv] using h

theorem order_inactive (b : Point m) {j : Fin n} (hj : j ∉ A.active M) :
    (A.target M b).coreOrder j = 0 := by
  apply le_antisymm _ zero_le
  refine Finset.sup_le fun k hk => ?_
  have hz : k j = 0 := by
    rcases Finset.mem_union.mp hk with hk | hk
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hk
      apply le_antisymm _ zero_le
      exact le_of_not_gt fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hl, h⟩)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      exact Pi.single_eq_of_ne (fun h : j = i => hj (h ▸ hi)) _
  simp only [hz, inv_zero, le_refl]

/-- The target works for *every* summand index. -/
theorem target_compatible (b : Point m) (hM : ∀ i, ∃ j, 0 < M i j) :
    Compatible A (A.target M b) M b := by
  let D := fun i => max (threshold (A.core i).κ |b i|) ((A.core i).L + |b i| + 1)
  let t : Exponent m := fun i => (D i).toNNReal
  let B := A.target M b
  have hsize i : D i ≤ mass (M i) B.boundaries := by
    obtain ⟨j, hj⟩ := hM i
    have hr : (t i : ℝ) ≤ (M i j : ℝ) * ratioBound M t := ratioBound_le t hj
    have he : (ratioBound M t : ℝ) ≤ (B.core j).L :=
      le_add_of_nonneg_left (A.targetκ_pos M).le
    calc
      D i ≤ (t i : ℝ) := Real.le_coe_toNNReal _
      _ ≤ (M i j : ℝ) * (B.core j).L := hr.trans (mul_le_mul_of_nonneg_left he (M i j).property)
      _ ≤ _ := Finset.single_le_sum (fun a _ =>
        mul_nonneg (M i a).property (B.core a).Lpos.le) (Finset.mem_univ j)
  refine ⟨hM, ?_, fun i => (le_max_left _ _).trans (hsize i),
    fun i => (le_max_right _ _).trans (hsize i), ?_, le_rfl, ?_⟩
  · exact fun i j h => ratioBound_le (fun l => ⟨(A.core l).κ, (A.core l).pos.le⟩) h
  · exact fun k hk => Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
  · intro i
    obtain ⟨j, hj⟩ := hM i
    have he : A.coreOrder i ≤ M i j * B.coreOrder j := by
      rcases eq_or_lt_of_le (show 0 ≤ A.coreOrder i from zero_le) with hz | hp
      · rw [← hz]; exact zero_le
      · exact (ratioBound_le A.coreOrder hj).trans (mul_le_mul_of_nonneg_left
          (A.order_active M b (A.active_of_pos M hp hj)) zero_le)
    exact (NNReal.coe_le_coe.mpr he).trans (Finset.single_le_sum (fun a _ =>
      mul_nonneg (M i a).property (B.coreOrder a).property) (Finset.mem_univ j))

end Region
end Dulac.Algebra
