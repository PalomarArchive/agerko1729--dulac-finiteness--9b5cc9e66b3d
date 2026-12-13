module

public import Dulac.Surface.Patch
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

/-! # Extending the field from the physical part of the surface -/

namespace Dulac.Surface

open Filter Set
open scoped Topology Manifold ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem eq_closure {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] [T2Space B]
    {D : Set A} {x : A} {f g : A → B} (hx : x ∈ closure D)
    (hc : ContinuousAt f x) (hd : ContinuousAt g x)
    (h : ∀ᶠ y in 𝓝 x, y ∈ D → f y = g y) : f x = g x := by
  have : NeBot (𝓝[D] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  have he : f =ᶠ[𝓝[D] x] g := eventually_nhdsWithin_iff.mpr h
  exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
    ((hd.tendsto.mono_left nhdsWithin_le_nhds).congr' he.symm)

theorem near_closure {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] [T2Space B]
    {D : Set A} {x : A} {f g : A → B}
    (hc : ∀ᶠ y in 𝓝 x, ContinuousAt f y) (hd : ∀ᶠ y in 𝓝 x, ContinuousAt g y)
    (h : ∀ᶠ y in 𝓝 x, y ∈ D → f y = g y) :
    ∀ᶠ y in 𝓝 x, y ∈ closure D → f y = g y := by
  filter_upwards [hc, hd, eventually_eventually_nhds.mpr h] with y hc' hd' he hy
  exact eq_closure hy hc' hd' he

def Patch.OnPhysical {D : Set E} {x : E} (B : Patch D x) (X : E → E) : Prop :=
  ∀ᶠ y in 𝓝 x, y ∈ D → X y = B.vector y

theorem Patch.models [CompleteSpace E] {D : Set E} {x : E} (B : Patch D x)
    {X Y : E → E} (h : B.OnPhysical X) (hc : Continuous Y) (hy : EqOn Y X D) : B.Models Y :=
  near_closure (.of_forall fun _ => hc.continuousAt)
    (B.analytic_vector.eventually_analyticAt.mono fun _ ha => ha.continuousAt)
    (h.mono fun _ he hm => (hy hm).trans (he hm))

/-- Agreeing on D suffices. Density forces agreement with every analytic
model on the part of its domain in the closure of D. -/
theorem extend [FiniteDimensional ℝ E] {D : Set E} {X : E → E}
    (h : ∀ x ∈ closure D, ∃ B : Patch D x, B.OnPhysical X) :
    ∃ Y, ContDiff ℝ ∞ Y ∧ EqOn Y X D ∧ Atlas Y D := by
  classical
  let t (y : E) := if y ∈ D then {X y} else univ
  have ht : ∀ y, Convex ℝ (t y) := by
    intro y
    unfold t
    split <;> simp [convex_singleton, convex_univ]
  have hloc (x : E) : ∃ f : E → E, AnalyticAt ℝ f x ∧ ∀ᶠ y in 𝓝 x, f y ∈ t y := by
    by_cases hx : x ∈ closure D
    · obtain ⟨B, hb⟩ := h x hx
      refine ⟨B.vector, B.analytic_vector, ?_⟩
      filter_upwards [hb] with y hy
      by_cases hm : y ∈ D
      · simp [t, hm, hy hm]
      · simp [t, hm]
    · refine ⟨fun _ => 0, analyticAt_const, ?_⟩
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      have hn : y ∉ D := fun he => hy (subset_closure he)
      simp [t, hn]
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ,E) (n := ⊤) ht (by
    intro x
    obtain ⟨f,hf,he⟩ := hloc x
    exact ⟨_, hf.eventually_analyticAt.and he, f, fun _ hy =>
      hy.1.contDiffAt.contDiffWithinAt.contMDiffWithinAt, fun _ hy => hy.2⟩)
  have hd : ContDiff ℝ ∞ (g : E → E) := g.contMDiff.contDiff
  have he : EqOn (g : E → E) X D := fun x hx => by simpa [t, hx] using hg x
  refine ⟨g, hd, he, fun x hx => ?_⟩
  obtain ⟨B,hB⟩ := h x hx
  exact ⟨B, B.models hB hd.continuous he⟩

end Dulac.Surface
