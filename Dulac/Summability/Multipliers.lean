module

public import Dulac.Summability.PrimitiveBound

@[expose] public section

/-!
# Uniform multipliers and vanishing traces

Multiplication by one bounded analytic function preserves every
grade. When the multiplier vanishes at zero the resolvent has
zero trace, as is seen before summing either index.
-/

noncomputable section

namespace Dulac.Summability

variable {A : Domain} {r : ℝ}

namespace Family

variable (p : Family A r) (f : Piece (A.dom 0))

def multiply : Family A r where
  grows := p.grows
  term l :=
    { f x := f.f x * (p.term l).f x
      diff := (f.diff.mono (A.antitone (Nat.zero_le _))).mul (p.term l).diff
      bound := f.bound * (p.term l).bound
      norm_le := by
        intro x hx
        rw [norm_mul]
        exact mul_le_mul (f.norm_le _ (A.antitone (Nat.zero_le _) hx)) ((p.term l).norm_le _ hx)
          (norm_nonneg _) f.nonneg }
  summable := by simpa only [mul_left_comm (r ^ _)] using p.summable.mul_left f.bound

theorem value_multiply (x : ℂ) : (p.multiply f).value x = f.f x * p.value x := tsum_mul_left

theorem cost_multiply : (p.multiply f).cost = f.bound * p.cost := by
  simp only [cost, multiply, mul_left_comm (r ^ _), tsum_mul_left]

theorem value_seriesSum_zero {ι : Type*} (q : ι → Family A r) (hq : Summable (fun i => (q i).cost))
    (hr : 1 < r) : (seriesSum q hq hr).value 0 = ∑' i, (q i).value 0 :=
  value_seriesSum_of_mem q hq hr (fun l => Or.inr (A.zero_mem_disk l))

theorem solve_zero {a : ℝ} (ha : a ≠ 0) (h : r < Real.exp (A.damping |a|))
    (hz : ∀ l, (p.term l).f 0 = 0) : (p.solve ha h).value 0 = 0 := by
  rw [solve, value_seriesSum_zero]
  have he (l : ℕ) : (A.solveTerm ha p.grows h (p.term l)).value 0 = 0 := by
    rw [Domain.solveTerm, value_seriesSum_zero]
    simp [Domain.grade, Domain.segmentPiece, Domain.segment, Domain.integrand, Domain.flow, hz]
  simp [he]

theorem exists_solve_zero {b a : ℝ} (hb : 0 < b) (h : r < Real.exp (A.damping b))
    (hle : b ≤ |a|) (hz : ∀ l, (p.term l).f 0 = 0) :
    ∃ q : Family A r, q.cost ≤ A.price r b / |a| * p.cost ∧ q.value 0 = 0 ∧
      ∀ x ∈ A.common, A.op a q.value x = p.value x := by
  have ha := abs_pos.mp (hb.trans_le hle)
  have hr := h.trans_le (Real.exp_le_exp.mpr (A.damping_mono hle))
  refine ⟨p.solve ha hr, ?_, p.solve_zero ha hr hz, fun _ hx => p.op_solve ha hr hx⟩
  rw [cost_solve]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (A.price_le p.grows h hle) (abs_nonneg _)) p.cost_nonneg

variable (q : ℕ → Family A r)

def rangeSum : ℕ → Family A r
  | 0 => (q 0).scale 0
  | k + 1 => (rangeSum k).plus (q k)

theorem cost_rangeSum (k : ℕ) : (rangeSum q k).cost = ∑ i ∈ Finset.range k, (q i).cost := by
  induction k with
  | zero => simp [rangeSum, cost_scale]
  | succ k ih => rw [rangeSum, cost_plus, Finset.sum_range_succ, ih]

theorem value_rangeSum (k : ℕ) {x : ℂ} (hx : x ∈ A.common) :
    (rangeSum q k).value x = ∑ i ∈ Finset.range k, (q i).value x := by
  induction k with
  | zero => simp [rangeSum, value_scale]
  | succ k ih => rw [rangeSum, value_plus _ _ hx, Finset.sum_range_succ, ih]

end Family
end Dulac.Summability
