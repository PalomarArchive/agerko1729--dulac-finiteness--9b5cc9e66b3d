module

public import Dulac.Summability.Flow
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

/-!
# The transport equation for the kernel

The derivative in the integration variable is the negative of
the weighted differential operator in the initial variable.
-/

noncomputable section

open Filter Topology

namespace Dulac.Summability.Domain

variable (A : Domain) {e x t : ℂ}

def jac (e x t : ℂ) := A.root e x t / A.den e x t

theorem flow_x (hd : A.den e x t ∈ Complex.slitPlane) :
    HasDerivAt (fun z => A.flow e z t) (A.jac e x t) x := by
  have h : HasDerivAt (fun z => A.den e z t) (e * t * ((A.k : ℂ) * x ^ (A.k - 1))) x :=
    ((hasDerivAt_pow A.k x).const_mul (e * t)).const_add 1
  have hu := (hasDerivAt_id x).mul (((h.clog hd).neg.div_const (A.k : ℂ)).cexp)
  have hk : x ^ A.k = x * x ^ (A.k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel A.rank]
  refine hu.congr_deriv ?_
  change 1 * A.root e x t + x * (A.root e x t * (-(e * t * ((A.k : ℂ) * x ^ (A.k - 1)) / A.den e x t) / A.k)) = _
  unfold jac
  field_simp [A.k_ne, Complex.slitPlane_ne_zero hd]
  rw [den, hk]
  ring

theorem flow_t (hd : A.den e x t ∈ Complex.slitPlane) :
    HasDerivAt (A.flow e x) (-(e / A.k) * x ^ (A.k + 1) * A.jac e x t) t := by
  have h : HasDerivAt (A.den e x) (e * x ^ A.k) t := by
    change HasDerivAt (fun t => 1 + e * t * x ^ A.k) _ _
    simpa only [id_eq, mul_one] using ((((hasDerivAt_id t).const_mul e).mul_const (x ^ A.k)).const_add 1)
  have hu := (((h.clog hd).neg.div_const (A.k : ℂ)).cexp).const_mul x
  refine hu.congr_deriv ?_
  change x * (A.root e x t * (-(e * x ^ A.k / A.den e x t) / A.k)) = _
  rw [jac, pow_succ]; ring

def dampingFactor (e : ℂ) (a : ℝ) (t : ℂ) := Complex.exp (-((a : ℂ) * (e / A.k)) * t)

def integrand (e : ℂ) (a : ℝ) (f : ℂ → ℂ) (x t : ℂ) := A.dampingFactor e a t * f (A.flow e x t)

def integrandDx (e : ℂ) (a : ℝ) (f : ℂ → ℂ) (x t : ℂ) :=
  A.dampingFactor e a t * (deriv f (A.flow e x t) * A.jac e x t)

@[simp] theorem integrand_zero (e : ℂ) (a : ℝ) (f : ℂ → ℂ) (x : ℂ) :
    A.integrand e a f x 0 = f x := by simp [integrand, dampingFactor]

theorem integrand_x (a : ℝ) {f : ℂ → ℂ} (hd : A.den e x t ∈ Complex.slitPlane)
    (hf : DifferentiableAt ℂ f (A.flow e x t)) :
    HasDerivAt (fun z => A.integrand e a f z t) (A.integrandDx e a f x t) x :=
  (hf.hasDerivAt.comp x (A.flow_x hd)).const_mul _

theorem integrand_t (a : ℝ) {f : ℂ → ℂ} (hd : A.den e x t ∈ Complex.slitPlane)
    (hf : DifferentiableAt ℂ f (A.flow e x t)) :
    HasDerivAt (A.integrand e a f x)
      (-(e / A.k) * (x ^ (A.k + 1) * A.integrandDx e a f x t + a * A.integrand e a f x t)) t := by
  have hw := ((hasDerivAt_id t).const_mul (-((a : ℂ) * (e / A.k)))).cexp
  refine (hw.mul (hf.hasDerivAt.comp t (A.flow_t hd))).congr_deriv ?_
  simp only [integrand, integrandDx, dampingFactor, id_eq, Function.comp_apply]
  ring

theorem continuousAt_Dx (a : ℝ) {f : ℂ → ℂ} {z : ℂ × ℝ}
    (hd : A.den e z.1 z.2 ∈ Complex.slitPlane) (hf : AnalyticAt ℂ f (A.flow e z.1 z.2)) :
    ContinuousAt (fun z : ℂ × ℝ => A.integrandDx e a f z.1 z.2) z := by
  have hc : ContinuousAt (fun z : ℂ × ℝ => A.den e z.1 z.2) z := by unfold den; fun_prop
  have hu : ContinuousAt (fun z : ℂ × ℝ => A.root e z.1 z.2) z := ((hc.clog hd).neg.div_const _).cexp
  have hy : ContinuousAt (fun z : ℂ × ℝ => A.flow e z.1 z.2) z := continuousAt_fst.mul hu
  have hw : ContinuousAt (fun z : ℂ × ℝ => A.dampingFactor e a z.2) z := by unfold dampingFactor; fun_prop
  exact hw.mul ((hf.deriv.continuousAt.comp (f := fun z : ℂ × ℝ => A.flow e z.1 z.2) hy).mul (hu.div hc (Complex.slitPlane_ne_zero hd)))

end Dulac.Summability.Domain
