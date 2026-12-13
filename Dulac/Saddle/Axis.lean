module

public import Dulac.Flow.AnalyticCurve
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-!
# Analytic division along a coordinate axis

Integrating the partial derivative along horizontal line segments
produces a single analytic quotient near the origin. Analyticity in
both variables follows by lifting the power series to continuous arcs.
-/

noncomputable section

open Set Filter Topology

namespace Dulac.Saddle.Axis

abbrev J := Set.Icc (0:ℝ) 1
abbrev Point := ℝ × ℝ

def clip : ℝ → J := Set.projIcc 0 1 zero_le_one

lemma clip_val {u : ℝ} (hu : u ∈ J) : (clip u).val = u := by
  simp [clip,Set.projIcc_of_mem _ hu]

def run (g : C(J,ℝ)) (u : ℝ) := g (clip u)

lemma continuous_run (g : C(J,ℝ)) : Continuous (run g) :=
  g.continuous.comp continuous_projIcc

def integralL : C(J,ℝ) →ₗ[ℝ] ℝ where
  toFun g := ∫ u in 0..1, run g u
  map_add' g h := intervalIntegral.integral_add ((continuous_run g).intervalIntegrable _ _)
    ((continuous_run h).intervalIntegrable _ _)
  map_smul' a g := intervalIntegral.integral_smul a (run g)

def integral : C(J,ℝ) →L[ℝ] ℝ := integralL.mkContinuous 1 fun g ↦ by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (fun u _ ↦ g.norm_coe_le_norm (clip u))
  change ‖∫ u in 0..1, g (clip u)‖ ≤ _
  simpa using h

def line (x : Point) (u : ℝ) : Point := (u*x.1,x.2)

lemma norm_line (x : Point) {u : ℝ} (hu : u ∈ J) : ‖line x u‖ ≤ ‖x‖ := by
  rw [Prod.norm_def,Prod.norm_def]
  refine max_le_max ?_ le_rfl
  rw [line,norm_mul,Real.norm_of_nonneg hu.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hu.2

def segmentL : Point →ₗ[ℝ] C(J,Point) where
  toFun x := ⟨fun t ↦ line x t,by unfold line; fun_prop⟩
  map_add' x y := by ext t <;> simp [line,mul_add]
  map_smul' c x := by ext t <;> simp [line,mul_left_comm]

def segment : Point →L[ℝ] C(J,Point) := segmentL.mkContinuous 1 fun x ↦ by
  rw [one_mul,ContinuousMap.norm_le _ (norm_nonneg _)]
  exact fun u ↦ norm_line x u.property

lemma uniform_segment {P : Point → Prop} (hp : ∀ᶠ x in 𝓝 (0:Point), P x) :
    ∀ᶠ x in 𝓝 (0:Point), ∀ u ∈ J, P (line x u) := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp hp
  refine Metric.eventually_nhds_iff.mpr ⟨r,hr,fun x hx u hu ↦ h ?_⟩
  rw [dist_zero_right] at hx ⊢
  exact (norm_line x hu).trans_lt hx

/-- Integration of a bivariate analytic function along horizontal segments. -/
def average (f : Point → ℝ) (x : Point) : ℝ := ∫ u in 0..1, f (line x u)

lemma analytic_average {f : Point → ℝ} (hf : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (average f) 0 := by
  obtain ⟨g,hg,he⟩ := AnalyticCurve.local_lift (X := J) hf
  have h₀ : segment 0 = ContinuousMap.const J 0 := by rw [map_zero]; rfl
  rw [← h₀] at hg he
  have ha := (integral.analyticAt _).comp (hg.comp (segment.analyticAt 0))
  apply ha.congr
  filter_upwards [(segment.continuous.tendsto 0).eventually he] with x hx
  change (∫ u in 0..1, g (segment x) (clip u)) = ∫ u in 0..1, f (line x u)
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le zero_le_one] at hu
  change g (segment x) (clip u) = _
  rw [hx]
  change f (line x (clip u)) = _
  rw [clip_val hu]

def dx (f : Point → ℝ) (x : Point) := fderiv ℝ f x (1,0)

lemma analytic_dx {f : Point → ℝ} (hf : AnalyticAt ℝ f 0) : AnalyticAt ℝ (dx f) 0 :=
  ((ContinuousLinearMap.apply ℝ ℝ ((1,0) : Point)).analyticAt _).comp hf.fderiv

/-- The divided difference and its value on the axis. -/
theorem divide_x {f : Point → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ g : Point → ℝ, AnalyticAt ℝ g 0 ∧ (∀ y, g (0,y) = dx f (0,y)) ∧
      ∀ᶠ x in 𝓝 (0:Point), f x - f (0,x.2) = x.1 * g x := by
  let g := average (dx f)
  refine ⟨g,analytic_average (analytic_dx hf),?_,?_⟩
  · intro y; simp [g,average,line]
  filter_upwards [uniform_segment hf.eventually_analyticAt,
    uniform_segment (analytic_dx hf).eventually_analyticAt] with x hx hx'
  have hc : ContinuousOn (fun u ↦ x.1 * dx f (line x u)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro u hu
    exact (continuousAt_const.mul ((hx' u hu).continuousAt.comp
      (show ContinuousAt (line x) u by unfold line; fun_prop))).continuousWithinAt
  have hd (u : ℝ) (hu : u ∈ uIcc 0 1) :
      HasDerivAt (fun u ↦ f (line x u)) (x.1 * dx f (line x u)) u := by
    rw [uIcc_of_le zero_le_one] at hu
    have hi : HasDerivAt (line x) (x.1,0) u := by
      unfold line
      simpa using ((hasDerivAt_id u).mul_const x.1).prodMk (hasDerivAt_const u x.2)
    have hh := (hx u hu).differentiableAt.hasFDerivAt.comp_hasDerivAt u hi
    rw [show (x.1,(0:ℝ)) = x.1 • ((1,0):Point) by simp,map_smul] at hh
    exact hh
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at he
  simpa [g,average,line] using he.symm

end Dulac.Saddle.Axis
