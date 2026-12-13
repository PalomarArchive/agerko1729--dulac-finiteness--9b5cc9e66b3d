module

public import Dulac.Recovery.Maximum
public import Mathlib.LinearAlgebra.Finsupp.LSum

@[expose] public section

/-!
# Generalized powers on the logarithmic cover

Polynomials have a single coefficient at each real exponent. The coefficients
are vectors and the norm estimates are independent of the vector space.
-/

noncomputable section

namespace Dulac.Recovery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The lifted power `s ^ a` for `T = -Log s`. -/
def power (a : ℝ) (T : ℂ) : ℂ := Complex.exp (-(a : ℂ) * T)

@[simp] theorem power_zero (T : ℂ) : power 0 T = 1 := by simp [power]

lemma power_add (a b : ℝ) (T : ℂ) : power (a + b) T = power a T * power b T := by
  simp only [power, Complex.ofReal_add, neg_add, add_mul, Complex.exp_add]

@[simp] theorem norm_power (a : ℝ) (T : ℂ) : ‖power a T‖ = Real.exp (-a * T.re) := by
  simp [power, Complex.norm_exp, Complex.mul_re]

/-- Evaluation collects equal powers in a finitely supported vector. -/
def eval (T : ℂ) : (ℝ →₀ E) →ₗ[ℂ] E :=
  Finsupp.lsum ℂ fun a ↦ power a T • LinearMap.id

lemma eval_eq_sum (T : ℂ) (p : ℝ →₀ E) :
    eval T p = ∑ a ∈ p.support, power a T • p a := rfl

@[simp] lemma eval_single (T : ℂ) (a : ℝ) (v : E) :
    eval T (Finsupp.single a v) = power a T • v := by
  simp [eval, Finsupp.lsum_single]

lemma differentiable_eval (p : ℝ →₀ E) : Differentiable ℂ (fun T ↦ eval T p) := by
  simp only [eval_eq_sum, power]
  fun_prop

lemma norm_eval {p : ℝ →₀ E} {β : ℝ} (h : ∀ a ∈ p.support, β ≤ a)
    {T : ℂ} (hT : 0 ≤ T.re) :
    ‖eval T p‖ ≤ (∑ a ∈ p.support, ‖p a‖) * Real.exp (-β * T.re) := by
  rw [eval_eq_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
  rw [norm_smul, norm_power, mul_comm]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (h a ha)) hT)) (norm_nonneg _)

namespace Core

variable (d : Core)

lemma norm_term {a : ℝ} (ha : 0 ≤ a) (v : E) {T : ℂ} (hT : T ∈ d.domain) :
    ‖power a T • v‖ ≤ Real.exp (-a * d.L) * ‖v‖ := by
  rw [norm_smul, norm_power]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hT.1.le (neg_nonpos.mpr ha))) (norm_nonneg _)

/-- Sharp exponential decay throughout a winding core for high powers. -/
theorem poly_decay {p : ℝ →₀ E} {β M : ℝ} (hβ : 0 ≤ β)
    (h : ∀ a ∈ p.support, β ≤ a) (hM : ∀ T ∈ d.domain, ‖eval T p‖ ≤ M)
    {T : ℂ} (hT : T ∈ d.domain) :
    ‖eval T p‖ ≤ M * Real.exp (-β * d.gain T) := by
  refine d.maximum (B := ∑ a ∈ p.support, ‖p a‖)
    hβ (differentiable_eval p) hM ?_ hT
  intro z hz
  refine (norm_eval h (d.Lpos.trans hz.1).le).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (sub_le_self _ d.Lpos.le) (neg_nonpos.mpr hβ)))
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

end Core

end Dulac.Recovery
