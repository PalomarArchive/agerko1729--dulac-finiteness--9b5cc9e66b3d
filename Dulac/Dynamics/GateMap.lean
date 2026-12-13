module

public import Dulac.Dynamics.OrientedGate
public import Dulac.ReturnMap.Endpoint

@[expose] public section

/-!
# Passage maps through analytic gates

The tracking condition is only needed locally at the selected
crossings. It composes, and gives isolated fixed points of a
closed itinerary from isolation of the physical trajectories.
-/

namespace Dulac.Surface.Gate

open Set Filter Function TopologicalSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : E → E} {D : Set E} {K : ℕ → NonemptyCompacts E} {x y z : E}
  {A : Gate X D K x} {B : Gate X D K y} {C : Gate X D K z} {f g : ℝ → ℝ}

/-- The passage agrees with the selected crossings, and close to
each of them is realized by trajectories remaining near that cycle. -/
def Tracks (A : Gate X D K x) (B : Gate X D K y) (f : ℝ → ℝ) : Prop :=
  ∀ᶠ i in selected, f (A.seq i) = B.seq i ∧ ContinuousAt f (A.seq i) ∧
    ∀ U, IsOpen U → (K i : Set E) ⊆ U → ∀ᶠ t in 𝓝 (A.seq i),
      Runs X (D ∩ U) (A.chart.arc t) (B.chart.arc (f t))

theorem Tracks.agree (h : A.Tracks B f) : ∀ᶠ i in selected, f (A.seq i) = B.seq i :=
  h.mono fun _ hi => hi.1

theorem Tracks.trans (h : A.Tracks B f) (k : B.Tracks C g) : A.Tracks C (g ∘ f) := by
  filter_upwards [h,k] with i hi hki
  have ht : Tendsto f (𝓝 (A.seq i)) (𝓝 (B.seq i)) := hi.1 ▸ hi.2.1.tendsto
  refine ⟨(congrArg g hi.1).trans hki.1, hki.2.1.comp_of_eq hi.2.1 hi.1, fun U ho hU => ?_⟩
  filter_upwards [hi.2.2 U ho hU,ht.eventually (hki.2.2 U ho hU)] with t h₁ h₂
  exact h₁.trans h₂

theorem Tracks.congr (h : A.Tracks B f) (hp : A.Oriented) (he : f =ᶠ[𝓝[>] 0] g) :
    A.Tracks B g := by
  have hej : ∀ᶠ t in 𝓝[>] 0, f =ᶠ[𝓝 t] g := by
    filter_upwards [self_mem_nhdsWithin,eventually_eventually_nhdsWithin.mpr he] with t ht h'
    rwa [nhdsWithin_eq_nhds.mpr (isOpen_Ioi.mem_nhds ht)] at h'
  filter_upwards [h,hp.tends.eventually hej] with i hi he'
  refine ⟨he'.eq_of_nhds.symm.trans hi.1,hi.2.1.congr_of_eventuallyEq he'.symm,fun U ho hU => ?_⟩
  filter_upwards [hi.2.2 U ho hU,he'] with t ht heq
  rwa [← heq]

theorem Tracks.isolation (h : A.Tracks A f) (hX : Continuous X)
    (hK : ∀ i, (K i : Set E) ∈ limitCyclesIn X D) :
    ∀ᶠ i in selected, ReturnMap.IsolatedFixed f (A.seq i) := by
  filter_upwards [h,A.visits.filter_mono selected_le,
    (A.tends.eventually (A.chart.eventually_isolated hX)).filter_mono selected_le]
    with i hi hv hiso
  refine ⟨hi.1,hiso _ (hK i) hv.1 (fun b => f b = b) (fun U ho hu => ?_)⟩
  filter_upwards [hi.2.2 U ho hu] with b hb _ he
  simpa only [he] using hb

theorem Tracks.not_trichotomy (h : A.Tracks A f) (hX : Continuous X)
    (hK : ∀ i, (K i : Set E) ∈ limitCyclesIn X D) (ha : A.Oriented) :
    ¬ReturnMap.Trichotomy f := by
  intro htri
  obtain ⟨_,hi,hn⟩ := ((h.isolation hX hK).and (ha.tends.eventually htri.no_isolated_fixed)).exists
  exact hn hi

/-- Analytic identities can be detected on the nonzero gate crossings. -/
theorem identity {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : Gate X D K x) {u v : ℝ → F} (hu : AnalyticAt ℝ u 0) (hv : AnalyticAt ℝ v 0)
    (he : ∀ᶠ i in selected, u (A.seq i) = v (A.seq i)) : u =ᶠ[𝓝 0] v := by
  have ht : Tendsto A.seq selected (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨A.tends.mono_left selected_le,(A.visits.filter_mono selected_le).mono fun _ hi => hi.2⟩
  rcases hu.eventually_eq_or_eventually_ne hv with h | h
  · exact h
  · obtain ⟨_,h₁,h₂⟩ := (he.and (ht.eventually h)).exists
    exact (h₂ h₁).elim

theorem slope_pos (hp : A.Oriented) (hf : DifferentiableAt ℝ f 0)
    (h₀ : f 0 = 0) (hn : deriv f 0 ≠ 0) (h : ∀ᶠ i in selected, 0 < f (A.seq i)) :
    0 < deriv f 0 := by
  rcases hn.lt_or_gt with hneg | hpos
  · have ht : Tendsto A.seq selected (𝓝[≠] 0) := hp.tends.mono_right
      (nhdsWithin_mono _ (fun _ ht => ne_of_gt ht))
    have he := ht.eventually (hf.hasDerivAt.tendsto_slope.eventually_lt_const hneg)
    obtain ⟨i,hi,hm,hs⟩ := (hp.and (h.and he)).exists
    have hlt := (slope_neg_iff_of_le hi.le).mp hs
    rw [h₀] at hlt
    exact (hlt.not_gt hm).elim
  · exact hpos

variable [CompleteSpace E]

/-- Scalar coordinate of an analytic event on physical orbits. -/
theorem map_of_event (A : Gate X D K x) (B : Gate X D K y)
    (hK : ∀ i, IsPeriodicOrbit X (K i)) (hm : ∀ i, (K i : Set E) ⊆ D)
    {k : E → E} (hk : Transition X D x y k)
    (hlev : ∀ᶠ u in 𝓝 x, B.chart.height (k u) = B.chart.height y) :
    ∃ f : ℝ → ℝ, AnalyticAt ℝ f 0 ∧ f 0 = 0 ∧ A.Tracks B f := by
  let F := k ∘ A.chart.arc
  let f := B.chart.coord ∘ F
  have hF : AnalyticAt ℝ F 0 := hk.analytic.comp_of_eq A.chart.arc_an A.chart.base
  have h₀ : F 0 = y := (congrArg k A.chart.base).trans hk.base
  have hf : AnalyticAt ℝ f 0 := B.chart.coord_an.comp_of_eq hF h₀
  refine ⟨f,hf,(congrArg B.chart.coord h₀).trans B.chart.coord_base,?_⟩
  have ht : Tendsto F (𝓝 0) (𝓝 y) := h₀ ▸ hF.continuousAt.tendsto
  have ha : Tendsto A.chart.arc (𝓝 0) (𝓝 x) := by
    simpa only [A.chart.base] using A.chart.arc_an.continuousAt.tendsto
  have hloc : ∀ᶠ a in 𝓝 0, F a ∈ B.locus := by
    filter_upwards [ht.eventually B.chart.level,ha.eventually hlev] with a hl hlevel
    exact hl hlevel
  have hseq := A.tends.mono_left selected_le
  filter_upwards [A.visits.filter_mono selected_le,B.meets.filter_mono selected_le,
    (A.converges.mono_left selected_le).eventually hk.follows,hseq.eventually hloc.eventually_nhds,
    hseq.eventually hf.eventually_analyticAt,hseq.eventually A.chart.arc_an.eventually_analyticAt,
    hseq.eventually A.chart.maps] with i hi hb hpass hS hf' ha' hphys
  obtain ⟨hmem,htrack⟩ := hpass _ (hK i) (hm i) hi.1
  have he : F (A.seq i) = B.point i :=
    B.chart.single _ (hK i) (hm i) ⟨hmem,hS.self_of_nhds⟩ hb.1
  refine ⟨(congrArg B.chart.coord he).trans hb.2,hf'.continuousAt,fun U ho hU => ?_⟩
  filter_upwards [ha'.continuousAt.tendsto.eventually (htrack U ho hU),
    hphys.2.2 (hm i hi.1),hS] with t ht' hd hl
  have hrun := ht' hd
  have heq : B.chart.arc (f t) = k (A.chart.arc t) :=
    B.chart.covers _ hl (subset_closure hrun.stop.1)
  rwa [heq]

end Dulac.Surface.Gate
