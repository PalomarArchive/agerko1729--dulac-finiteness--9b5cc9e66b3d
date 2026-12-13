module

public import Dulac.Uniqueness
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

/-! # Analytic local parametrizations of the physical surface

The phase space is the closure of an open surface D in an ambient
Banach space. At its boundary a local parametrization still extends
analytically across the boundary in the coordinate plane. -/

namespace Dulac.Surface

open Set Filter Function
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A centred chart of the closure of D, with a polynomial generator
and an analytic, nowhere locally vanishing change of speed. -/
structure Patch (D : Set E) (x : E) where
  coord : E → Plane
  lift : Plane → E
  ac : AnalyticAt ℝ coord x
  al : AnalyticAt ℝ lift 0
  c0 : coord x = 0
  l0 : lift 0 = x
  cl : ∀ᶠ u in 𝓝 (0 : Plane), coord (lift u) = u
  lc : ∀ᶠ y in 𝓝 x, y ∈ closure D → lift (coord y) = y
  interior : ∀ᶠ u in 𝓝 (0 : Plane), lift u ∈ D → lift ⁻¹' D ∈ 𝓝 u
  P : Poly
  Q : Poly
  rate : Plane → ℝ
  ar : AnalyticAt ℝ rate 0
  nz : rate 0 ≠ 0

namespace Patch

variable {D : Set E} {x : E} (B : Patch D x)

noncomputable def model (u : Plane) := B.rate u • field B.P B.Q u

noncomputable def vector (y : E) := fderiv ℝ B.lift (B.coord y) (B.model (B.coord y))

def Models (X : E → E) : Prop := ∀ᶠ y in 𝓝 x, y ∈ closure D → X y = B.vector y

theorem analytic_model : AnalyticAt ℝ B.model 0 :=
  B.ar.smul (analytic_field _ _ _ (mem_univ _))

theorem ct : Tendsto B.coord (𝓝 x) (𝓝 0) := B.c0 ▸ B.ac.continuousAt.tendsto

theorem lt : Tendsto B.lift (𝓝 0) (𝓝 x) := by simpa [B.l0] using B.al.continuousAt.tendsto

theorem inverse_derivative [CompleteSpace E] :
    ∀ᶠ u in 𝓝 (0 : Plane), ∀ v, fderiv ℝ B.coord (B.lift u) (fderiv ℝ B.lift u v) = v := by
  filter_upwards [B.al.eventually_analyticAt, B.lt.eventually B.ac.eventually_analyticAt,
    eventually_eventually_nhds.mpr B.cl] with u hl hc he v
  have he' : B.coord ∘ B.lift =ᶠ[𝓝 u] id := he
  have hd := (hc.differentiableAt.hasFDerivAt.comp u hl.differentiableAt.hasFDerivAt).unique
    ((hasFDerivAt_id u).congr_of_eventuallyEq he')
  exact congrArg (fun L : Plane →L[ℝ] Plane => L v) hd

theorem push [CompleteSpace E] {X : E → E} (h : B.Models X) :
    ∀ᶠ y in 𝓝 x, y ∈ closure D → fderiv ℝ B.coord y (X y) = B.model (B.coord y) := by
  filter_upwards [h, B.lc, B.ct.eventually B.inverse_derivative] with y hy he hd hm
  rw [hy hm]
  simpa [vector, he hm] using hd (B.model (B.coord y))

theorem analytic_vector [CompleteSpace E] : AnalyticAt ℝ B.vector x := by
  have ha : AnalyticAt ℝ (fun u => fderiv ℝ B.lift u (B.model u)) 0 :=
    ((ContinuousLinearMap.id ℝ (Plane →L[ℝ] E)).analyticAt_bilinear _).comp
      (B.al.fderiv.prod B.analytic_model)
  exact ha.comp_of_eq B.ac B.c0

end Patch

def Atlas (X : E → E) (D : Set E) : Prop :=
  ∀ x ∈ closure D, ∃ B : Patch D x, B.Models X

end Dulac.Surface
