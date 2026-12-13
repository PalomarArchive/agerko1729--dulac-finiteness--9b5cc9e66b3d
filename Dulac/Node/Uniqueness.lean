module

public import Dulac.Node.Coefficients

@[expose] public section

/-!
# Uniqueness on a common wedge

The contraction applies to bounded functions as well as to
weighted presentations. Thus comparing different integration
rays needs only the equation and the trace of channel one.
-/

noncomputable section

open Filter Topology

namespace Dulac.Node.Data

open Summability

variable (D : Data) {q : ℕ → ℂ} {N : ℝ} {x : ℂ}

theorem norm_feed (hq : ∀ n, ‖q n‖ ≤ N) (hx : x ∈ D.A.common) (n : ℕ) :
    ‖feed (D.weights x) q n‖ ≤ ((n : ℝ) + 1) * D.M * N := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans
    (D.majorize n ((norm_nonneg _).trans (hq 0))))
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  exact mul_le_mul ((D.b j).norm_le _ (Or.inl hx)) (mul_le_mul_of_nonneg_left (hq _) (Nat.cast_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) (D.b j).nonneg

theorem norm_rhs (hq : ∀ n, ‖q n‖ ≤ N) (hx : x ∈ D.A.common) (n : ℕ) :
    ‖D.rhs q n x‖ ≤ D.upper n * N := by
  unfold rhs force
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_mul]
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left (D.E.norm_le _ (Or.inl hx)) (abs_nonneg (shift n)))
    (hq n) (norm_nonneg _) (mul_nonneg (abs_nonneg _) D.E.nonneg)
  have h₂ := mul_le_mul (D.high.norm_le _ (Or.inl hx)) (D.norm_feed hq hx n) (norm_nonneg _) D.high.nonneg
  refine (add_le_add h₁ h₂).trans_eq ?_
  unfold upper
  ring

theorem price_ge : 4 / D.A.a ≤ D.A.price D.r |D.a| := by
  rw [Domain.price, le_div_iff₀ (sub_pos.mpr (D.A.grade_lt_one D.rate))]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by norm_num) D.A.pos.le)
  exact (sub_le_self _ (mul_nonneg (zero_lt_one.trans D.grows).le (Real.exp_pos _).le)).trans D.grows.le

variable {f : ℕ → ℂ → ℂ} (hd : ∀ n, DifferentiableOn ℂ (f n) D.A.common)
  (ht : Tendsto (f 1) (𝓝[D.A.common] 0) (𝓝 0))
  (he : ∀ n x, x ∈ D.A.common → D.A.op (D.eigen n) (f n) x = D.rhs (fun i => f i x) n x)

include hd ht he in
theorem improved_bound (hb : ∀ n x, x ∈ D.A.common → ‖f n x‖ ≤ N) (n : ℕ)
    (x : ℂ) (hx : x ∈ D.A.common) : ‖f n x‖ ≤ N / 2 := by
  have hN := (norm_nonneg _).trans (hb n x hx)
  by_cases hn : n = 1
  · subst n
    have hder (y : ℂ) (hy : y ∈ D.A.common) : ‖deriv (f 1) y‖ ≤ 2 * D.M * N := by
      have h := he 1 y hy
      simp [Domain.op, eigen, rhs, force, shift] at h
      have heq : deriv (f 1) y = -feed (D.weights y) (fun i => f i y) 1 := by
        apply mul_left_cancel₀ (pow_ne_zero (D.A.k + 1) (D.A.not_zero hy))
        simpa only [mul_neg] using h
      rw [heq, norm_neg]
      convert D.norm_feed (fun i => hb i _ hy) hy 1 using 1
      norm_num
    refine (D.A.bound_primitive (hd 1) ht hder hx).trans ?_
    have h₁ := D.A.radius_le (l := 0) (Or.inl hx) D.Rpos.le D.size
    have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) D.majorant_nonneg) hN)
    linarith [mul_le_mul_of_nonneg_right D.resonant hN]
  have ha := abs_pos.mp ((abs_pos.mpr D.ne).trans_le (D.eigen_le hn))
  have hh (y : ℂ) (hy : y ∈ D.A.common) : ‖D.A.op (D.eigen n) (f n) y‖ ≤ D.upper n * N := by
    rw [he _ _ hy]; exact D.norm_rhs (fun i => hb i _ hy) hy n
  refine (D.A.bound_solution ha (hd n) (hb n) hh hx).trans ?_
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right D.price_ge (abs_nonneg _))
    ((norm_nonneg _).trans (hh x hx))).trans ?_
  rw [← mul_assoc]
  simpa only [one_div, div_eq_inv_mul, mul_one] using mul_le_mul_of_nonneg_right (D.price_bound hn) hN

include hd ht he in
theorem vanish (hb : ∀ n x, x ∈ D.A.common → ‖f n x‖ ≤ N) (n : ℕ)
    (x : ℂ) (hx : x ∈ D.A.common) : f n x = 0 := by
  have h : ∀ j : ℕ, ∀ n x, x ∈ D.A.common → ‖f n x‖ ≤ N * (1 / 2) ^ j := by
    intro j; induction j with
    | zero => simpa using hb
    | succ j ih =>
      intro n x hx
      refine (D.improved_bound hd ht he ih n x hx).trans_eq ?_
      rw [pow_succ]; ring
  have hl : Tendsto (fun j : ℕ => N * (1 / 2) ^ j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul N
  exact norm_le_zero_iff.mp (ge_of_tendsto hl (Eventually.of_forall fun j => h j n x hx))

end Dulac.Node.Data
