module

public import Dulac.Algebra.Contract

@[expose] public section

/-!
# Differences of substitutions

A telescoping identity for powers represents the difference even
when the two inputs have unrelated presentations. The Lipschitz
estimate uses the cost of a specified presentation of their difference.
-/

noncomputable section

open Filter Topology

namespace Dulac.Algebra

variable {n : ℕ} {A : Region n} {G : Grids n} {r : ℝ}
  (hg : ∀ i, Generated (G i)) {δ : ℝ}

namespace Family

variable (u v w : Family A G r)

def diffPow : ℕ → Family A G r
  | 0 => w.scale 0
  | k + 1 => ((diffPow k).product u hg).plus (w.product (v.pow hg k) hg)

theorem cost_diffPow (hu : u.cost ≤ δ) (hv : v.cost ≤ δ) (k : ℕ) :
    (diffPow hg u v w k).cost ≤ w.cost * Param.speed δ k := by
  have hd := u.cost_nonneg.trans hu
  induction k with
  | zero => simp [diffPow, cost_scale]
  | succ k ih =>
    rw [diffPow, cost_plus, cost_product, cost_product, cost_pow, Param.speed_succ, mul_add, ← mul_assoc]
    exact add_le_add (mul_le_mul ih hu u.cost_nonneg (mul_nonneg w.cost_nonneg (Param.speed_nonneg hd k)))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v.cost_nonneg hv k) w.cost_nonneg)

theorem value_diffPow {T : CPoint n} (hT : T ∈ A.common) (h : w.value T = v.value T - u.value T) (k : ℕ) :
    (diffPow hg u v w k).value T = v.value T ^ k - u.value T ^ k := by
  induction k with
  | zero => simp [diffPow, value_scale]
  | succ k ih =>
    rw [diffPow, value_plus _ _ hT, value_product _ _ _ hT, value_product _ _ _ hT, value_pow _ _ _ hT, ih, h]
    ring

end Family

namespace Param.Contract

variable {p : Param A G r} (h : p.Contract δ)

include h hg in
theorem diff {u v w : Family A G r} (hu : u.cost ≤ δ) (hv : v.cost ≤ δ)
    (hw : ∀ T ∈ A.common, w.value T = v.value T - u.value T) :
    ∃ s : Family A G r, s.cost ≤ w.cost / 2 ∧
      ∀ T ∈ A.common, s.value T = p.value T (v.value T) - p.value T (u.value T) := by
  let b := fun k => (p.term k).product (Family.diffPow hg u v w k) hg
  have hc (k) : (b k).cost ≤ w.cost * ((p.term k).cost * speed δ k) := by
    rw [show (b k).cost = (p.term k).cost * (Family.diffPow hg u v w k).cost from Family.cost_product _ _ _,
      mul_left_comm w.cost]
    exact mul_le_mul_of_nonneg_left (Family.cost_diffPow hg u v w hu hv k) (p.term k).cost_nonneg
  have hd := h.summable.mul_left w.cost
  have hs := Summable.of_nonneg_of_le (fun k => (b k).cost_nonneg) hc hd
  refine ⟨Family.seriesSum b hs p.wide p.grows, ?_, fun T hT => ?_⟩
  · rw [Family.cost_seriesSum]
    refine (hs.tsum_le_tsum hc hd).trans ?_
    rw [tsum_mul_left, div_eq_mul_inv]
    simpa only [one_div] using mul_le_mul_of_nonneg_left h.half w.cost_nonneg
  have hv' := (p.summable_norm hT ((v.norm_value hT).trans (hv.trans h.le))).of_norm
  have hu' := (p.summable_norm hT ((u.norm_value hT).trans (hu.trans h.le))).of_norm
  rw [Family.value_seriesSum _ _ _ _ hT, value, value, ← hv'.tsum_sub hu']
  refine tsum_congr fun k => ?_
  rw [show (b k).value T = (p.term k).value T * (Family.diffPow hg u v w k).value T
    from Family.value_product _ _ _ hT, Family.value_diffPow hg u v w hT (hw T hT), mul_sub]

include h hg in
theorem lipschitz {T : CPoint n} (hT : T ∈ A.common) {z w : ℂ} (hz : ‖z‖ ≤ δ) (hw : ‖w‖ ≤ δ) :
    ‖p.value T z - p.value T w‖ ≤ ‖z - w‖ / 2 := by
  let c := Family.const hg p.wide p.grows
  obtain ⟨s, hs, he⟩ := h.diff hg (u := c w) (v := c z) (w := c (z - w))
    (by simpa [c] using hw) (by simpa [c] using hz) (by simp [c])
  have h' := (s.norm_value hT).trans hs
  rw [he T hT] at h'
  simpa [c] using h'

include h hg in
theorem unique {T : CPoint n} (hT : T ∈ A.common) {z w : ℂ} (hz : ‖z‖ ≤ δ) (hw : ‖w‖ ≤ δ)
    (hz' : p.value T z = z) (hw' : p.value T w = w) : z = w := by
  have he := h.lipschitz hg hT hz hw
  rw [hz', hw'] at he
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (z - w)]))

include h hg in
theorem solution_bound {T : CPoint n} (hT : T ∈ A.common) {z : ℂ} (hz : ‖z‖ ≤ δ)
    (hz' : p.value T z = z) : ‖z‖ ≤ 2 * ‖p.value T 0‖ := by
  have he := h.lipschitz hg hT hz (show ‖(0 : ℂ)‖ ≤ δ by simpa using h.pos.le)
  rw [hz', sub_zero] at he
  linarith [norm_sub_norm_le z (p.value T 0)]

include h hg in
theorem eval {v : Family A G r} (hv : v.cost ≤ δ) : ∃ w : Family A G r,
    w.cost ≤ δ ∧ ∀ T ∈ A.common, w.value T = p.value T (v.value T) := by
  let u := Family.const hg p.wide p.grows 0
  obtain ⟨s, hs, he⟩ := h.diff hg (u := u) (v := v) (w := v) (by simpa [u] using h.pos.le) hv (by simp [u])
  refine ⟨s.plus (p.term 0), ?_, fun T hT => ?_⟩
  · rw [Family.cost_plus]
    linarith [h.const]
  rw [Family.value_plus _ _ hT, he _ hT, Family.value_const, value_zero, sub_add_cancel]

end Param.Contract
end Dulac.Algebra
