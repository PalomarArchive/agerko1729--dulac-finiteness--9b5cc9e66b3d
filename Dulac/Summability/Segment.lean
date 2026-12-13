module

public import Dulac.Summability.Characteristic
public import Dulac.Summability.ParamIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# A finite characteristic segment

On each grade the entire segment stays in the domain of the
integrand. The transport equation therefore integrates to an
exact difference of endpoint values.
-/

noncomputable section

open Filter Topology MeasureTheory Set

namespace Dulac.Summability.Domain

variable (A : Domain) {e : ℂ} (he : A.Ray e) (a : ℝ) {i : ℕ} (f : Piece (A.dom i)) (j : ℕ)

def segment (e : ℂ) (a : ℝ) (f : ℂ → ℂ) (j : ℕ) (x : ℂ) :=
  (e / A.k) * ∫ t in (j : ℝ)..j + 1, A.integrand e a f x t

def op (a : ℝ) (f : ℂ → ℂ) (x : ℂ) := x ^ (A.k + 1) * deriv f x + a * f x

include he in
theorem segment_regular {x : ℂ} (hx : x ∈ A.dom (i + j + 1)) {t : ℝ} (ht : t ∈ uIcc (j : ℝ) (j + 1)) :
    A.den e x t ∈ Complex.slitPlane ∧ AnalyticAt ℂ f.f (A.flow e x t) := by
  rw [uIcc_of_le (lt_add_one _).le] at ht
  obtain ⟨hd, hy⟩ := A.dom_flow he hx ((Nat.cast_nonneg _).trans ht.1) ht.2
  exact ⟨hd, f.diff.analyticOnNhd (A.isOpen_dom _) _ hy⟩

include he in
theorem segment_equation {x : ℂ} (hx : x ∈ A.dom (i + j + 1)) :
    DifferentiableAt ℂ (A.segment e a f.f j) x ∧
      A.op a (A.segment e a f.f j) x =
        A.integrand e a f.f x j - A.integrand e a f.f x (j + 1) := by
  let U := A.dom (i + j + 1)
  let S := uIcc (j : ℝ) (j + 1)
  let c := e / (A.k : ℂ)
  let F := fun (x : ℂ) (t : ℝ) => A.integrand e a f.f x t
  let D := fun (x : ℂ) (t : ℝ) => A.integrandDx e a f.f x t
  let E := fun x t => -c * (x ^ (A.k + 1) * D x t + a * F x t)
  have ht (x : ℂ) (hx : x ∈ U) (t : ℝ) (ht : t ∈ S) : HasDerivAt (F x) (E x t) t := by
    obtain ⟨h, h'⟩ := A.segment_regular he f j hx ht
    exact (A.integrand_t a h h'.differentiableAt).comp_ofReal
  have hF (x : ℂ) (hx : x ∈ U) : ContinuousOn (F x) S :=
    fun t ht' => (ht x hx t ht').continuousAt.continuousWithinAt
  have hD : ContinuousOn (Function.uncurry D) (U ×ˢ S) := by
    intro z hz
    obtain ⟨h, h'⟩ := A.segment_regular he f j hz.1 hz.2
    exact (A.continuousAt_Dx a h h').continuousWithinAt
  have hd (x : ℂ) (hx : x ∈ U) (t : ℝ) (ht : t ∈ S) : HasDerivAt (fun y => F y t) (D x t) x := by
    obtain ⟨h, h'⟩ := A.segment_regular he f j hx ht
    exact A.integrand_x a h h'.differentiableAt
  obtain ⟨hi, hd'⟩ := integral_derivative ((A.isOpen_dom _).mem_nhds hx) hF hD hd
  have hg : HasDerivAt (A.segment e a f.f j) (c * ∫ t in (j : ℝ)..j + 1, D x t) x := hd'.const_mul c
  refine ⟨hg.differentiableAt, ?_⟩
  have hj : IntervalIntegrable (F x) volume j (j + 1) := (hF _ hx).intervalIntegrable
  have hh := (hi.const_mul (x ^ (A.k + 1))).add (hj.const_mul (a : ℂ))
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt (ht _ hx) (hh.const_mul (-c))
  simp only [E, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hi.const_mul _) (hj.const_mul _)] at heq
  rw [op, hg.deriv]
  change x ^ (A.k + 1) * (c * ∫ t in (j : ℝ)..j + 1, D x t) +
    a * (c * ∫ t in (j : ℝ)..j + 1, F x t) = _
  have hr : F x (j + 1) = A.integrand e a f.f x (j + 1) := by simp [F]
  rw [hr] at heq
  linear_combination -heq

end Dulac.Summability.Domain
