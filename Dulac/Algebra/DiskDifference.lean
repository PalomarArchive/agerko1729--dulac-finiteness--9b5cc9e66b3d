module

public import Dulac.Algebra.DiskSum
public import Dulac.Algebra.ContractDifference

@[expose] public section

/-! # Differences of substitutions with a retained parameter -/

noncomputable section

open Filter Topology

namespace Dulac.Algebra

variable {n : ℕ} {A : Region n} {G : Grids n} {r ρ : ℝ}
  (hg : ∀ i, Generated (G i)) {δ : ℝ}

namespace Disk

variable (u v w : Disk A G r ρ)

def diffPow : ℕ → Disk A G r ρ
  | 0 => w.const hg 0
  | k + 1 => ((diffPow k).product u hg).plus (w.product (v.pow hg k) hg)

theorem cost_diffPow (hu : u.cost ≤ δ) (hv : v.cost ≤ δ) (k : ℕ) :
    (diffPow hg u v w k).cost ≤ w.cost * Param.speed δ k := by
  have hd := u.cost_nonneg.trans hu
  induction k with
  | zero => simp [diffPow]
  | succ k ih =>
    rw [diffPow, cost_plus, cost_product, cost_product, cost_pow, Param.speed_succ, mul_add, ← mul_assoc]
    exact add_le_add (mul_le_mul ih hu u.cost_nonneg (mul_nonneg w.cost_nonneg (Param.speed_nonneg hd k)))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v.cost_nonneg hv k) w.cost_nonneg)

theorem value_diffPow {T : CPoint n} (hT : T ∈ A.common) {z : ℂ} (hz : ‖z‖ ≤ ρ)
    (h : w.value T z = v.value T z - u.value T z) (k : ℕ) :
    (diffPow hg u v w k).value T z = v.value T z ^ k - u.value T z ^ k := by
  induction k with
  | zero => simp [diffPow]
  | succ k ih =>
    rw [diffPow, value_plus _ _ hT hz, value_product _ _ _ hT hz, value_product _ _ _ hT hz,
      value_pow _ _ _ hT hz, ih, h]
    ring

end Disk

namespace Param.Contract

variable {p : Param A G r} (h : p.Contract δ)

include h hg in
theorem increment {u w : Disk A G r ρ} (hv : u.cost + w.cost ≤ δ) :
    ∃ s : Disk A G r ρ, s.cost ≤ w.cost / 2 ∧
      ∀ T ∈ A.common, ∀ z : ℂ, ‖z‖ ≤ ρ →
        s.value T z = p.value T (u.value T z + w.value T z) - p.value T (u.value T z) := by
  let v := u.plus w
  have hv' : v.cost ≤ δ := (u.cost_plus w).le.trans hv
  have hu := (le_add_of_nonneg_right w.cost_nonneg).trans hv
  let b := fun k => (Disk.single u.positive 0 (p.term k)).product (Disk.diffPow hg u v w k) hg
  have hc (k) : (b k).cost ≤ w.cost * ((p.term k).cost * speed δ k) := by
    simp only [b, Disk.cost_product, Disk.cost_single, pow_zero, mul_one]
    rw [mul_left_comm w.cost]
    exact mul_le_mul_of_nonneg_left (Disk.cost_diffPow hg u v w hu hv' k) (p.term k).cost_nonneg
  have hd := h.summable.mul_left w.cost
  have hs := Summable.of_nonneg_of_le (fun k => (b k).cost_nonneg) hc hd
  refine ⟨Disk.seriesSum b hs, ?_, fun T hT z hz => ?_⟩
  · rw [Disk.cost_seriesSum]
    refine (hs.tsum_le_tsum hc hd).trans ?_
    rw [tsum_mul_left, div_eq_mul_inv]
    simpa only [one_div] using mul_le_mul_of_nonneg_left h.half w.cost_nonneg
  have he : v.value T z = u.value T z + w.value T z := u.value_plus w hT hz
  have hw : w.value T z = v.value T z - u.value T z := by rw [he, add_sub_cancel_left]
  have hv' := (p.summable_norm hT ((v.norm_value hT hz).trans (hv'.trans h.le))).of_norm
  have hu' := (p.summable_norm hT ((u.norm_value hT hz).trans (hu.trans h.le))).of_norm
  have heq := hv'.tsum_sub hu'
  change _ = p.value T (v.value T z) - p.value T (u.value T z) at heq
  rw [← he, ← heq, Disk.value_seriesSum _ _ hT hz]
  refine tsum_congr fun k => ?_
  unfold b
  rw [Disk.value_product _ _ _ hT hz, Disk.value_single, pow_zero, mul_one,
    Disk.value_diffPow hg u v w hT hz hw, mul_sub]

end Param.Contract
end Dulac.Algebra
