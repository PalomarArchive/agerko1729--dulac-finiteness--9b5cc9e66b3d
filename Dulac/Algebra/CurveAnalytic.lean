module

public import Dulac.Algebra.AnalyticFamily
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section

/-!
# Analyticity tested on complex curves

The Cauchy estimates, identity argument and scalar slices in Lemma 4.3
only use analyticity after composition with complex analytic curves.
This predicate also permits norm-uniform limits without requiring a
several-variable uniform convergence theorem.
-/

noncomputable section

open Filter Topology Metric

namespace Dulac.Algebra

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup H] [NormedSpace ℂ H]

def CurveAnalytic (f : E → F) (U : Set E) : Prop :=
  ∀ {γ : ℂ → E} {t : ℂ}, AnalyticAt ℂ γ t → γ t ∈ U → AnalyticAt ℂ (f ∘ γ) t

namespace CurveAnalytic

variable {U : Set E} {f : E → F}

theorem of_analytic (h : AnalyticOnNhd ℂ f U) : CurveAnalytic f U :=
  fun hγ hmem => (h _ hmem).comp hγ

theorem of_differentiableOn [CompleteSpace E] [CompleteSpace F] (hU : IsOpen U)
    (h : DifferentiableOn ℂ f U) : CurveAnalytic f U := by
  intro γ t hγ ht
  obtain ⟨V, hsub, hopen, htV⟩ := _root_.mem_nhds_iff.mp
    (hγ.eventually_analyticAt.and (hγ.continuousAt.eventually (hU.mem_nhds ht)))
  have hd : DifferentiableOn ℂ (f ∘ γ) V := h.comp
    (fun z hz => (hsub hz).1.differentiableAt.differentiableWithinAt) (fun z hz => (hsub hz).2)
  exact hd.analyticOnNhd hopen _ htV

theorem linear (h : CurveAnalytic f U) (L : F →L[ℂ] H) : CurveAnalytic (L ∘ f) U :=
  fun hγ hmem => (L.analyticAt _).comp (h hγ hmem)

theorem of_norming [CompleteSpace E] [CompleteSpace F] {I : Type*} {ev : I → F →L[ℂ] ℂ}
    (h : Norming ev) (hU : IsOpen U) {M : ℝ}
    (ha : ∀ i, CurveAnalytic (ev i ∘ f) U) (hb : ∀ i x, x ∈ U → ‖ev i (f x)‖ ≤ M) :
    CurveAnalytic f U := by
  intro γ t hγ ht
  obtain ⟨V, hsub, hopen, htV⟩ := _root_.mem_nhds_iff.mp
    (hγ.eventually_analyticAt.and (hγ.continuousAt.eventually (hU.mem_nhds ht)))
  exact h.analyticAt hopen (fun i z hz => (ha i (hsub hz).1 (hsub hz).2).differentiableAt.differentiableWithinAt)
    (fun i z hz => hb i (γ z) (hsub hz).2) htV

theorem tsum [CompleteSpace E] [CompleteSpace F] {g : ℕ → E → F} {M : ℕ → ℝ}
    (hU : IsOpen U) (hs : Summable M) (ha : ∀ i, CurveAnalytic (g i) U)
    (hb : ∀ i x, x ∈ U → ‖g i x‖ ≤ M i) :
    CurveAnalytic (fun x => ∑' i, g i x) U := by
  intro γ t hγ ht
  obtain ⟨V, hsub, hopen, htV⟩ := _root_.mem_nhds_iff.mp
    (hγ.eventually_analyticAt.and (hγ.continuousAt.eventually (hU.mem_nhds ht)))
  have hd : DifferentiableOn ℂ (fun z => ∑' i, g i (γ z)) V :=
    Complex.differentiableOn_tsum_of_summable_norm hs
      (fun i z hz => (ha i (hsub hz).1 (hsub hz).2).differentiableAt.differentiableWithinAt) hopen
      (fun i z hz => hb i (γ z) (hsub hz).2)
  exact hd.analyticOnNhd hopen _ htV

/-- Identity theorem using only analyticity on complex affine lines. -/
theorem eqOn_zero (hf : CurveAnalytic f U) (hU : IsOpen U) (hconn : IsPreconnected U)
    {z₀ : E} (h₀ : z₀ ∈ U) (hz₀ : f =ᶠ[𝓝 z₀] 0) : Set.EqOn f 0 U := by
  let V := {x | f =ᶠ[𝓝 x] 0}
  suffices hs : closure V ∩ U ⊆ V by
    have hu : U ⊆ V := hconn.subset_of_closure_inter_subset
      isOpen_setOfPred_eventually_nhds ⟨z₀, h₀, hz₀⟩ hs
    intro x hx
    have hy : f =ᶠ[𝓝 x] 0 := hu hx
    exact hy.self_of_nhds
  rintro x ⟨hV, hx⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU _ hx
  have hp : 0 < r / 4 := by positivity
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hV (r / 4) hp
  filter_upwards [ball_mem_nhds x hp] with z hz
  let γ : ℂ → E := fun t => y + t • (z - y)
  have hγ t : AnalyticAt ℂ γ t := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have ha : AnalyticOnNhd ℂ (f ∘ γ) (closedBall 0 1) := by
    intro t ht
    refine hf (hγ t) (hball ?_)
    have hn : ‖t‖ ≤ 1 := mem_closedBall_zero_iff.mp ht
    have hd : dist (γ t) y ≤ dist z y := by
      rw [dist_eq_norm_sub, dist_eq_norm_sub, show γ t - y = t • (z - y) by simp [γ], norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) hn
    rw [mem_ball] at hz ⊢
    linarith [dist_triangle (γ t) y x, dist_triangle z x y, dist_comm x y]
  have hg : (f ∘ γ) =ᶠ[𝓝 0] 0 := by
    have hgy : Tendsto γ (𝓝 0) (𝓝 y) := by
      have he : γ 0 = y := by simp [γ]
      rw [← he]
      exact (hγ 0).continuousAt
    exact hgy.eventually hy
  have he := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_closedBall _ _).isPreconnected (by simp) hg
  simpa [γ] using he (show (1 : ℂ) ∈ closedBall 0 1 by simp)

/-- Membership in any closed subspace propagates from an open patch. -/
theorem mem_submodule (hf : CurveAnalytic f U) (hU : IsOpen U) (hconn : IsPreconnected U)
    (S : Submodule ℂ F) (hS : IsClosed (S : Set F)) {z₀ : E}
    (h₀ : z₀ ∈ U) (hz₀ : ∀ᶠ z in 𝓝 z₀, f z ∈ S) : ∀ z ∈ U, f z ∈ S := by
  have : IsClosed (S : Set F) := hS
  have hm x : S.mkQL (f x) = 0 ↔ f x ∈ S := Submodule.Quotient.mk_eq_zero S
  have he := eqOn_zero (hf.linear S.mkQL) hU hconn h₀ (hz₀.mono fun x hx => (hm x).2 hx)
  exact fun x hx => (hm x).1 (he hx)

end CurveAnalytic
end Dulac.Algebra
