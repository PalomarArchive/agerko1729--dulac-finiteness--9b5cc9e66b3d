module

/-
Copyright (C) 2026 by Alex Gerko. See docs/FourCycles-LICENSE.txt.
Adapted from FourCycles/AnalyticCurve.lean in the H(2) project.
-/
public import Dulac.Uniqueness
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Lifting an analytic germ to continuous arcs

Each Taylor coefficient acts pointwise on arcs. Its operator
norm can only decrease, so the lifted series converges at
least on the original ball.
-/

open Set Filter Function
open scoped Topology
namespace Dulac.AnalyticCurve
noncomputable section

variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace X] [CompactSpace X] {n : ℕ}

def lift₀ (f : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F)
    (u : Fin n → C(X,E)) : C(X,F) :=
  ⟨fun t => f (fun i => u i t),f.cont.comp (continuous_pi (fun i => (u i).continuous))⟩

omit [CompactSpace X] [NormedSpace ℝ E] in
private theorem update_value [DecidableEq (Fin n)] (u : Fin n → C(X,E)) (i : Fin n) (v : C(X,E)) (t : X) :
    (fun j => update u i v j t) = update (fun j => u j t) i (v t) := by
  funext j
  by_cases h : j = i
  · subst j; rw [update_self,update_self]
  rw [update_of_ne h,update_of_ne h]

def liftLin (f : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F) :
    MultilinearMap ℝ (fun _ : Fin n => C(X,E)) C(X,F) where
  toFun := lift₀ f
  map_update_add' u i x y := by
    apply ContinuousMap.ext; intro t
    change f (fun j => update u i (x+y) j t) = f (fun j => update u i x j t)+f (fun j => update u i y j t)
    rw [update_value,update_value,update_value]
    exact f.map_update_add _ _ _ _
  map_update_smul' u i c x := by
    apply ContinuousMap.ext; intro t
    change f (fun j => update u i (c • x) j t) = c • f (fun j => update u i x j t)
    rw [update_value,update_value]
    exact f.map_update_smul _ _ _ _

theorem bound (f : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F) (u : Fin n → C(X,E)) :
    ‖liftLin f u‖ ≤ ‖f‖ * ∏ i, ‖u i‖ := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  exact fun t => f.le_opNorm_mul_prod_of_le (fun i => (u i).norm_coe_le_norm t)

def lift (f : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => C(X,E)) C(X,F) :=
  (liftLin (X := X) f).mkContinuous ‖f‖ (bound (X := X) f)

theorem lift_le (f : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F) : ‖lift (X := X) f‖ ≤ ‖f‖ :=
  ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) (bound (X := X) f)

def series (p : FormalMultilinearSeries ℝ E F) : FormalMultilinearSeries ℝ C(X,E) C(X,F) :=
  fun n => lift (p n)

theorem radius (p : FormalMultilinearSeries ℝ E F) : p.radius ≤ (series (X := X) p).radius :=
  FormalMultilinearSeries.radius_le_of_le (fun n => lift_le (p n))

theorem local_lift [CompleteSpace F] {f : E → F} {y : E} (hf : AnalyticAt ℝ f y) :
    ∃ g : C(X,E) → C(X,F), AnalyticAt ℝ g (ContinuousMap.const X y) ∧
      ∀ᶠ u in 𝓝 (ContinuousMap.const X y), ∀ t, g u t = f (u t) := by
  obtain ⟨p,r,hp⟩ := hf
  let q := series (X := X) p
  have hrad : r ≤ q.radius := hp.r_le.trans (radius p)
  have hq := q.hasFPowerSeriesOnBall (hp.r_pos.trans_le hrad)
  let u₀ := ContinuousMap.const X y
  let g := fun u : C(X,E) => q.sum (u-u₀)
  have h₀ : AnalyticAt ℝ q.sum (u₀-u₀) := by rw [sub_self]; exact hq.analyticAt
  refine ⟨g,h₀.comp (f := fun u => u-u₀) (analyticAt_id.sub analyticAt_const),?_⟩
  filter_upwards [Metric.eball_mem_nhds u₀ hp.r_pos] with u hu t
  let v := u-u₀
  have hv : v ∈ Metric.eball 0 r := by simpa [v,Metric.mem_eball,edist_eq_enorm_sub] using hu
  have ht : v t ∈ Metric.eball 0 r := by
    rw [Metric.mem_eball,edist_zero_right] at hv ⊢
    exact (enorm_le_iff_norm_le.mpr (v.norm_coe_le_norm t)).trans_lt hv
  have he := (ContinuousMap.evalCLM ℝ (M := F) t).hasSum
    (hq.hasSum (Metric.eball_subset_eball hrad hv))
  rw [zero_add] at he
  have h : HasSum (fun n => p n (fun _ => v t)) (g u t) := he
  rw [h.unique (hp.hasSum ht)]
  change f (y + (u t-y)) = f (u t)
  rw [add_sub_cancel]

end
end Dulac.AnalyticCurve
