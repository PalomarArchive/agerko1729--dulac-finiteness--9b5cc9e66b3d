module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section

/-! # Factoring an analytic increment by the displacement -/

namespace Dulac

open Filter
open scoped Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- Currying the last variable of the power series gives an analytic
matrix of divided differences. It agrees with the derivative at the centre. -/
theorem analytic_difference {f : E → F} {x : E} (h : AnalyticAt 𝕜 f x) :
    ∃ g : E → (E →L[𝕜] F), AnalyticAt 𝕜 g x ∧ g x = fderiv 𝕜 f x ∧
      ∀ᶠ y in 𝓝 x, f y - f x = g y (y - x) := by
  obtain ⟨p, hp⟩ := h
  have hr : 0 < p.shift.radius := by rw [p.radius_shift]; exact hp.radius_pos
  let g := fun y => p.shift.sum (y - x)
  have hg : HasFPowerSeriesAt g p.shift x := by
    simpa only [zero_add] using (p.shift.hasFPowerSeriesOnBall hr).hasFPowerSeriesAt.comp_sub x
  have he : p.shift.unshift (f x) = p := by
    funext n
    cases n with
    | zero =>
      ext v
      exact (hp.coeff_zero v).symm
    | succ n => exact (continuousMultilinearCurryRightEquiv' 𝕜 n E F).symm_apply_apply (p (n+1))
  have heq : f =ᶠ[𝓝 x] fun y => f x + g y (y-x) := by
    obtain ⟨_, hball⟩ := hg
    have hb := hball.unshift (z := f x)
    rw [he] at hb
    filter_upwards [hp.eventually_hasSum_sub, hb.eventually_hasSum_sub] with y hy hz
    exact hy.unique hz
  refine ⟨g, hg.analyticAt, ?_, heq.mono fun y hy => sub_eq_iff_eq_add'.mpr hy⟩
  have hd := (hg.analyticAt.differentiableAt.hasFDerivAt.clm_apply
    ((hasFDerivAt_id x).sub_const x)).const_add (f x)
  simp only [id_eq] at hd
  rw [heq.fderiv_eq, hd.fderiv]
  simp

end Dulac
