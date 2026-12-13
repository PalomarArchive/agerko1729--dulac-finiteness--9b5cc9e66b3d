module

public import Dulac.Dynamics.Triangular
public import Dulac.Resolution.Multiplicity

@[expose] public section

/-!
# Differential of a terminal polynomial generator

Order zero in the resolution tree forces a nonnilpotent
triangular real differential. The assertion persists under local
multiplication by a differentiable, nonvanishing speed.
-/

namespace Dulac.Resolution

open Geometry (v2 v2_real)
open Set Filter
open scoped Topology

noncomputable section
variable {P Q : Poly}

private theorem small_value {R : Poly} (h : Small (restriction R) 0) :
    eval R 0 ≠ 0 := by
  have hn : v2 R 0 0 ≠ 0 := by simpa using small_zero.mp h
  have he : v2 R 0 0 = (eval R 0 : ℂ) := by simpa only [Complex.ofReal_zero, show (0,0) = (0:Plane) from rfl] using v2_real R 0 0
  rw [he] at hn
  exact fun hh => hn (by rw [hh, Complex.ofReal_zero])

/-- The first component is divisible by `x`. The second is
`cx+by`, and either the first cofactor or `b` is nonzero at zero. -/
theorem Inv.elementary_factors (h : Inv P Q 0) (hz : eval Q 0 = 0) :
    ∃ a b c : Poly, P = MvPolynomial.X 0 * a ∧
      Q = MvPolynomial.X 0 * c + MvPolynomial.X 1 * b ∧
      (eval a 0 ≠ 0 ∨ eval b 0 ≠ 0) := by
  obtain ⟨a, ha, hs⟩ := h
  obtain ⟨c, hc⟩ := divide_difference Q
  have hz' : v2 Q 0 0 = 0 := by
    rw [show v2 Q 0 0 = (eval Q 0 : ℂ) by simpa only [Complex.ofReal_zero, show (0,0) = (0:Plane) from rfl] using v2_real Q 0 0, hz, Complex.ofReal_zero]
  obtain ⟨b, hb⟩ := divide_other (p := line Q) (by simp [hz'])
  refine ⟨a, b, c, ha, ?_, ?_⟩
  · rw [hc, hb, add_comm]
  rcases hs with hs | hs
  · exact Or.inl (small_value hs)
  right
  have he : restriction Q = Polynomial.X * restriction b := by
    rw [← restrict_y_mul, ← hb]
    exact Polynomial.funext (by simp)
  rw [he] at hs
  exact small_value (Small.deduct (k := 1) (by simpa only [pow_one] using hs)).2

private theorem factor_deriv (A : Poly) (L : Plane →L[ℝ] ℝ) :
    HasFDerivAt (fun y => L y * eval A y) (eval A 0 • L) 0 := by
  simpa using L.hasFDerivAt.fun_mul ((analytic_eval A 0 (mem_univ _)).differentiableAt.hasFDerivAt)

theorem Inv.elementary_differential (h : Inv P Q 0) (hz : field P Q 0 = 0) :
    ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      ∀ v, fderiv ℝ (field P Q) 0 v = (a*v.1, c*v.1 + b*v.2) := by
  obtain ⟨a, b, c, ha, hc, hs⟩ := h.elementary_factors (congrArg Prod.snd hz)
  let x := ContinuousLinearMap.fst ℝ ℝ ℝ
  let y := ContinuousLinearMap.snd ℝ ℝ ℝ
  have he : field P Q = fun v => (x v * eval a v, x v * eval c v + y v * eval b v) := by
    funext v
    simp [field, eval, ha, hc, x, y]
  have hd := (factor_deriv a x).prodMk ((factor_deriv c x).fun_add (factor_deriv b y))
  refine ⟨eval a 0, eval b 0, eval c 0, hs, fun v => ?_⟩
  rw [he, hd.fderiv]
  rfl

theorem Inv.triangular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : E → E} {C : Set E} {p : E} (h : Inv P Q 0) (B : Vertex.Chart X C p)
    (h₀ : B.coord p = 0) (hz : X p = 0) {m : Plane → ℝ}
    (hm : DifferentiableAt ℝ m 0) (hn : m 0 ≠ 0)
    (he : B.field =ᶠ[𝓝 0] fun v => m v • field P Q v) : B.Triangular := by
  have he' := B.eq_zero hz
  rw [h₀, he.eq_of_nhds] at he'
  have hv : field P Q 0 = 0 := (smul_eq_zero.mp he').resolve_left hn
  obtain ⟨a, b, c, hne, hD⟩ := h.elementary_differential hv
  have hf := (analytic_field P Q 0 (mem_univ _)).differentiableAt.hasFDerivAt
  have hd := (hm.hasFDerivAt.smul hf).congr_of_eventuallyEq he
  refine ⟨m 0 * a, m 0 * b, m 0 * c, hne.imp (mul_ne_zero hn) (mul_ne_zero hn), fun v => ?_⟩
  rw [h₀, hd.fderiv]
  simp [hv, hD, mul_assoc, mul_add]

end
end Dulac.Resolution
