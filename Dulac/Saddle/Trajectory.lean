module

public import Dulac.Saddle.Endpoint
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-!
# From the fixed point to the actual orbit

For entry coordinate `s = exp(-x)` the rescaled time is `u`, the
original time is `ux`, and the two components are `exp(-(1-u)x)`
and `exp(-ρux)(1+v(u,x))`. This file differentiates the integral
equation and identifies the prepared field along that curve.
-/

noncomputable section

open Set Dulac.Recovery

namespace Dulac.Saddle

def X (x u : ℝ) := Real.exp (-(1-u)*x)
def Y (ρ : Ratio) (x u : ℝ) := Real.exp (-ρ.val*u*x)

lemma X_deriv (x u : ℝ) : HasDerivAt (X x) (X x u * x) u := by
  unfold X
  convert ((((hasDerivAt_id u).const_sub 1).neg).mul_const x).exp using 1 <;>
    first | rfl | simp

lemma Y_deriv (ρ : Ratio) (x u : ℝ) : HasDerivAt (Y ρ x) (Y ρ x u * (-ρ.val*x)) u := by
  unfold Y
  convert (((hasDerivAt_id u).const_mul (-ρ.val)).mul_const x).exp using 1 <;>
    first | rfl | simp

lemma index_real (ρ : Ratio) (i : Index) (u x : ℝ) :
    (indexMode i).value ρ u x = ↑(X x u ^ (i.1+1) * Y ρ x u ^ (i.2+1)) := by
  unfold Mode.value power X Y
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,Complex.ofReal_exp]
  congr 1
  simp only [Mode.exponent,indexMode,Nat.cast_zero,add_zero]
  push_cast
  ring

variable {d : Core}

lemma derivative_primitive (v : Functions d) (T : d.domain) {u : ℝ} (hu : u ∈ Time) :
    HasDerivWithinAt (curve (integrate d v) T) (curve v T u) Time u := by
  have hc := continuous_curve v T
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  refine hd.hasDerivWithinAt.congr_of_mem ?_ hu
  intro y hy
  change integrate d v (clamp y,T) = _
  rw [integrate_apply,show clamp y = ⟨y,hy⟩ from clamp_eq ⟨y,hy⟩]

namespace Prepared

variable (h : Prepared) (ρ : Ratio) (hd : 1 ≤ d.κ * ρ.lower)
  {v : Functions d} {x : ℝ} (hx : d.L < x)

/-- The real relative correction at a positive input. -/
def correction (v : Functions d) (hx : d.L < x) (u : ℝ) : ℝ :=
  (curve v ⟨x,d.real_mem hx⟩ u).re

/-- Reality on the real input axis. -/
def RealValues (v : Functions d) : Prop :=
  ∀ u : Time, ∀ {x : ℝ} (hx : d.L < x), (v (u,⟨(x:ℂ),d.real_mem hx⟩)).im = 0

lemma term_real (hm : RealValues v) (u : Time) (i : Index) :
    (h.term ρ hd v i (u,⟨(x:ℂ),d.real_mem hx⟩)).re =
      (-ρ.val*x*(1+correction v hx u)) *
      (h.c i * X x u ^ (i.1+1) * (Y ρ x u * (1+correction v hx u)) ^ (i.2+1)) := by
  let z : Box d := (u,⟨(x:ℂ),d.real_mem hx⟩)
  have hv : v z = (correction v hx u : ℂ) := by
    apply Complex.ext
    · simp [z,correction,curve]
    · exact hm u hx
  change (h.c i • (kernel ρ i z * ((1+v)^(i.2+2)) z)).re = _
  rw [BoundedContinuousFunction.pow_apply]
  change ((h.c i:ℂ) * ((-(ρ.val:ℂ) * x * (indexMode i).value ρ u x) * (1+v z)^(i.2+2))).re = _
  rw [hv,index_real]
  norm_cast
  rw [mul_pow,pow_succ (1+correction v hx u) (i.2+1)]
  ring

lemma rhs_real (hm : RealValues v) (hv : ‖v‖ ≤ h.δ) (u : Time) :
    (h.rhs ρ hd v (u,⟨(x:ℂ),d.real_mem hx⟩)).re =
      -ρ.val*x*(1+correction v hx u) *
      h.perturb (X x u) (Y ρ x u * (1+correction v hx u)) := by
  let z : Box d := (u,⟨(x:ℂ),d.real_mem hx⟩)
  have he := (Complex.reCLM.comp (BoundedContinuousFunction.evalCLM ℝ z)).map_tsum
    (h.summable_norm ρ hd hv).of_norm
  change (h.rhs ρ hd v z).re = ∑' i, (h.term ρ hd v i z).re at he
  rw [he,perturb,← tsum_mul_left]
  exact tsum_congr fun i ↦ h.term_real ρ hd hx hm u i

lemma correction_deriv (hm : RealValues v) (hv : ‖v‖ ≤ h.δ)
    (he : v = h.picard ρ hd v) (u : Time) :
    HasDerivWithinAt (correction v hx)
      (-ρ.val*x*(1+correction v hx u) *
        h.perturb (X x u) (Y ρ x u * (1+correction v hx u))) Time u.val := by
  let T : d.domain := ⟨x,d.real_mem hx⟩
  have ha : HasDerivWithinAt (curve v T) (curve (h.rhs ρ hd v) T u.val) Time u.val := by
    nth_rw 1 [he]
    exact derivative_primitive _ T u.property
  have hb := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt u.val ha
  change HasDerivWithinAt (correction v hx)
    (h.rhs ρ hd v (clamp u.val,T)).re Time u.val at hb
  rwa [clamp_eq,h.rhs_real ρ hd hx hm hv u] at hb

def field (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1,-ρ.val*z.2*(1+h.perturb z.1 z.2))

def orbit (v : Functions d) (hx : d.L < x) (u : ℝ) : ℝ × ℝ :=
  (X x u,Y ρ x u * (1+correction v hx u))

theorem orbit_deriv (hm : RealValues v) (hv : ‖v‖ ≤ h.δ)
    (he : v = h.picard ρ hd v) {u : ℝ} (hu : u ∈ Time) :
    HasDerivWithinAt (orbit ρ v hx) (x • h.field ρ (orbit ρ v hx u)) Time u := by
  have hcorr := h.correction_deriv ρ hd hx hm hv he ⟨u,hu⟩
  have hd' := (X_deriv x u).hasDerivWithinAt.prodMk
    ((Y_deriv ρ x u).hasDerivWithinAt.mul (hcorr.const_add 1))
  unfold field orbit
  convert hd' using 1
  ext <;> dsimp <;> ring

end Prepared
end Dulac.Saddle
