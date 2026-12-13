module

public import Dulac.Node.Channels

@[expose] public section

/-!
# One step of the normalizer iteration

The step is linear on functions. Its cost bound is uniform over
all channels, including the resonant primitive.
-/

noncomputable section

open Filter Topology

namespace Dulac.Node.Data

open Summability

variable (D : Data) (q : ℕ → D.Fam) (n : ℕ) {N : ℝ}

def feedback : D.Fam := Family.rangeSum (fun j =>
  ((q (channel n j)).scale (channel n j)).multiply (D.b j)) (n + 1)

theorem value_feedback {x : ℂ} (hx : x ∈ D.A.common) :
    (D.feedback q n).value x = feed (D.weights x) (fun i => (q i).value x) n := by
  simp [feedback, Family.value_rangeSum _ _ hx, Family.value_multiply, Family.value_scale, feed, weights]

theorem cost_feedback (h : ∀ i, (q i).cost ≤ N) : (D.feedback q n).cost ≤ ((n : ℝ) + 1) * D.M * N := by
  rw [feedback, Family.cost_rangeSum]
  simp only [Family.cost_multiply, Family.cost_scale, Complex.norm_natCast]
  refine (Finset.sum_le_sum fun j _ => ?_).trans (D.majorize n ((q 0).cost_nonneg.trans (h 0)))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h _) (Nat.cast_nonneg _)) (D.b j).nonneg

def forcing : D.Fam :=
  (((q n).scale (-(shift n : ℂ))).multiply D.E).plus (((D.feedback q n).scale (-1)).multiply D.high)

theorem value_forcing {x : ℂ} (hx : x ∈ D.A.common) :
    (D.forcing q n).value x = D.rhs (fun i => (q i).value x) n x := by
  rw [forcing, Family.value_plus _ _ hx, Family.value_multiply, Family.value_multiply,
    Family.value_scale, Family.value_scale, value_feedback _ _ _ hx]
  unfold rhs force high
  ring

theorem zero_forcing (l : ℕ) : ((D.forcing q n).term l).f 0 = 0 := by
  simp [forcing, Family.plus, Family.multiply, D.zero, high]

theorem cost_forcing (h : ∀ i, (q i).cost ≤ N) : (D.forcing q n).cost ≤ D.upper n * N := by
  simp only [forcing, Family.cost_plus, Family.cost_multiply, Family.cost_scale,
    norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_one, one_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h n)
    (abs_nonneg _)) D.E.nonneg) (mul_le_mul_of_nonneg_left (D.cost_feedback q n h) D.high.nonneg)).trans_eq ?_
  unfold upper
  ring

theorem next (h : ∀ i, (q i).cost ≤ N) :
    ∃ v : D.Fam, v.cost ≤ N / 2 ∧ v.value 0 = 0 ∧ ∀ x ∈ D.A.common,
      D.A.op (D.eigen n) v.value x = D.rhs (fun i => (q i).value x) n x := by
  have hN := (q 0).cost_nonneg.trans (h 0)
  by_cases hn : n = 1
  · subst n
    let w := (D.feedback q 1).scale (-1)
    let v := w.primitive D.Rpos.le D.size
    refine ⟨v, ?_, w.primitive_zero _ _, fun x hx => ?_⟩
    · rw [Family.cost_primitive, Family.cost_scale, norm_neg, norm_one, one_mul]
      have he := D.cost_feedback q 1 h
      have h₁ := mul_le_mul_of_nonneg_left he D.Rpos.le
      have h₂ := mul_le_mul_of_nonneg_right D.resonant hN
      norm_num at h₁
      linarith
    have he := (w.hasDerivAt_primitive D.Rpos.le D.size hx).deriv
    rw [Domain.op, he, Family.value_scale, D.value_feedback _ _ hx]
    simp [eigen, shift, rhs, force]
  obtain ⟨v, hv, hz, he⟩ := (D.forcing q n).exists_solve_zero (abs_pos.mpr D.ne)
    D.rate (D.eigen_le hn) (D.zero_forcing q n)
  refine ⟨v, hv.trans ?_, hz, fun _ hx => (he _ hx).trans (D.value_forcing _ _ hx)⟩
  have hp := D.A.price_pos D.grows D.rate
  refine (mul_le_mul_of_nonneg_left (D.cost_forcing q n h) (div_nonneg hp.le (abs_nonneg _))).trans ?_
  rw [← mul_assoc]
  simpa only [one_div, div_eq_inv_mul, mul_one] using mul_le_mul_of_nonneg_right (D.price_bound hn) hN

end Dulac.Node.Data
