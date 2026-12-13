module

public import Dulac.Algebra.Disk

@[expose] public section

/-! # Summation on a fixed parameter disc -/

noncomputable section

open Filter Topology

namespace Dulac.Algebra.Disk

variable {n : ℕ} {A : Region n} {G : Grids n} {r ρ : ℝ}
  (p : ℕ → Disk A G r ρ) (hp : Summable (fun i => (p i).cost))

include hp in
theorem summable_double :
    Summable (Function.uncurry (fun i k => ((p i).term k).cost * ρ ^ k)) :=
  (summable_prod_of_nonneg (fun a => mul_nonneg ((p a.1).term a.2).cost_nonneg
    (pow_nonneg (p 0).positive.le _))).mpr ⟨fun i => (p i).sum_cost, hp⟩

include hp in
theorem summable_coeff (k : ℕ) : Summable (fun i => ((p i).term k).cost) := by
  have hs : Summable (fun i => ((p i).term k).cost * ρ ^ k) := (summable_double p hp).prod_symm.prod_factor k
  exact (hs.div_const (ρ ^ k)).congr fun _ => mul_div_cancel_right₀ _ (pow_ne_zero _ (p 0).positive.ne')

def seriesSum : Disk A G r ρ where
  ρ := ρ
  pos := (p 0).positive
  term k := Family.seriesSum _ (summable_coeff p hp k) (p 0).wide (p 0).grows
  summable := by
    have h := (summable_double p hp).prod_symm.prod
    refine h.congr fun k => ?_
    rw [Family.cost_seriesSum]
    exact tsum_mul_right (a := ρ ^ k) (f := fun i => ((p i).term k).cost)
  radius := rfl

theorem cost_seriesSum : (seriesSum p hp).cost = ∑' i, (p i).cost := by
  unfold cost
  rw [← (summable_double p hp).tsum_comm]
  refine tsum_congr fun k => ?_
  simp [seriesSum, Family.cost_seriesSum, tsum_mul_right]

theorem value_seriesSum {T : CPoint n} (hT : T ∈ A.common) {z : ℂ} (hz : ‖z‖ ≤ ρ) :
    (seriesSum p hp).value T z = ∑' i, (p i).value T z := by
  have hs : Summable (Function.uncurry (fun i k => ((p i).term k).value T * z ^ k)) := by
    refine (summable_double p hp).of_norm_bounded fun ⟨i, k⟩ => ?_
    change ‖((p i).term k).value T * z ^ k‖ ≤ _
    rw [norm_mul, norm_pow]
    exact mul_le_mul (((p i).term k).norm_value hT) (pow_le_pow_left₀ (norm_nonneg _) hz k)
      (pow_nonneg (norm_nonneg _) k) ((p i).term k).cost_nonneg
  unfold Param.value
  rw [← hs.tsum_comm]
  refine tsum_congr fun k => ?_
  simp [seriesSum, Family.value_seriesSum _ _ _ _ hT, tsum_mul_right]

end Dulac.Algebra.Disk
