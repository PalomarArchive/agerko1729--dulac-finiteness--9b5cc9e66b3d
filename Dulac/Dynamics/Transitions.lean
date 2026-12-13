module

public import Dulac.Dynamics.ClosedSegment
public import Dulac.Geometry.Compactification

@[expose] public section

/-!
# Composition of transitions in the physical phase space

A positive-time passage can be concatenated with a second one. Near
isolated cycles we only need an analytic extension of the endpoint
and control of the intervening trajectory in arbitrary open
neighbourhoods of the cycle.
-/

namespace Dulac.Surface

open Set Filter Function
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : E → E} {D U : Set E} {x y z : E} {f g : E → E}

/-- A trajectory of positive duration, contained in the indicated set. -/
def Runs (X : E → E) (D : Set E) (x y : E) : Prop :=
  ∃ (T : ℝ) (γ : ℝ → E), 0 < T ∧ γ 0 = x ∧ γ T = y ∧
    ∀ t ∈ Icc 0 T, HasDerivAt γ (X (γ t)) t ∧ γ t ∈ D

theorem Runs.start (h : Runs X D x y) : x ∈ D := by
  obtain ⟨T, γ, hT, rfl, _, h⟩ := h
  exact (h 0 (left_mem_Icc.mpr hT.le)).2

theorem Runs.stop (h : Runs X D x y) : y ∈ D := by
  obtain ⟨T, γ, hT, _, rfl, h⟩ := h
  exact (h T (right_mem_Icc.mpr hT.le)).2

theorem Runs.closed (h : Runs X D x x) (hn : X x ≠ 0) :
    ∃ s, IsPeriodicOrbit X s ∧ s ⊆ D ∧ x ∈ s := by
  obtain ⟨T, γ, hT, rfl, he, h⟩ := h
  exact ⟨γ '' Ico 0 T, periodicOrbit_of_closed hT he (fun t ht => (h t ht).1) hn,
    image_subset_iff.mpr fun t ht => (h t (Ico_subset_Icc_self ht)).2,
    mem_image_of_mem _ (left_mem_Ico.mpr hT)⟩

theorem Runs.trans (h : Runs X D x y) (k : Runs X D y z) : Runs X D x z := by
  obtain ⟨a, u, ha, h₀, h₁, hu⟩ := h
  obtain ⟨b, v, hb, h₂, h₃, hv⟩ := k
  let w (t : ℝ) := if t ≤ a then u t else v (t-a)
  have hl {t : ℝ} (ht : t ≤ a) : w t = u t := ite_eq_left ht
  have hr {t : ℝ} (ht : a ≤ t) : w t = v (t-a) := by
    rcases ht.eq_or_lt with rfl | ht'
    · rw [hl le_rfl, sub_self, h₁, h₂]
    · exact ite_eq_right ht'.not_ge
  have hshift (t : ℝ) (ht : t ∈ Icc a (a+b)) :
      HasDerivAt (fun s => v (s-a)) (X (w t)) t ∧ w t ∈ D := by
    rw [hr ht.1]
    have hd := hv (t-a) ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
    exact ⟨hd.1.comp_sub_const t a, hd.2⟩
  refine ⟨a+b,w,add_pos ha hb,(hl ha.le).trans h₀,?_,?_⟩
  · rw [hr (le_add_of_nonneg_right hb.le), add_sub_cancel_left, h₃]
  intro t ht
  rcases lt_trichotomy t a with hta | rfl | hat
  · rw [hl hta.le]
    obtain ⟨hd, hm⟩ := hu t ⟨ht.1,hta.le⟩
    exact ⟨hd.congr_of_eventuallyEq (eventually_of_mem (Iio_mem_nhds hta) fun _ h => hl h.le), hm⟩
  · obtain ⟨hd, hm⟩ := hshift t ⟨le_rfl,ht.2⟩
    have hright : HasDerivWithinAt w (X (w t)) (Ici t) t :=
      hd.hasDerivWithinAt.congr_of_mem (fun _ h => hr h) (mem_Ici.mpr le_rfl)
    have hleft : HasDerivWithinAt w (X (w t)) (Iic t) t := by
      rw [hl le_rfl]
      exact (hu t ⟨ht.1,le_rfl⟩).1.hasDerivWithinAt.congr_of_mem (fun _ h => hl h) (mem_Iic.mpr le_rfl)
    exact ⟨(hleft.union hright).hasDerivAt (by simp),hm⟩
  · obtain ⟨hd, hm⟩ := hshift t ⟨hat.le,ht.2⟩
    exact ⟨hd.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hat) fun _ h => hr h.le), hm⟩

/-- Local analytic continuation of an orbital passage. At nearby
points on physical periodic trajectories the map preserves that
trajectory. Perturbed physical points follow an actual trajectory
arbitrarily close to the selected orbit. -/
structure Transition (X : E → E) (D : Set E) (x y : E) (f : E → E) : Prop where
  base : f x = y
  analytic : AnalyticAt ℝ f x
  follows : ∀ᶠ w in 𝓝 x, ∀ s, IsPeriodicOrbit X s → s ⊆ D → w ∈ s →
    f w ∈ s ∧ ∀ U, IsOpen U → s ⊆ U → ∀ᶠ u in 𝓝 w, u ∈ D → Runs X (D ∩ U) u (f u)

theorem Transition.trans [CompleteSpace E] (h : Transition X D x y f)
    (k : Transition X D y z g) : Transition X D x z (g ∘ f) := by
  have ht : Tendsto f (𝓝 x) (𝓝 y) := h.base ▸ h.analytic.continuousAt.tendsto
  refine ⟨(congrArg g h.base).trans k.base, k.analytic.comp_of_eq h.analytic h.base, ?_⟩
  filter_upwards [h.follows, ht.eventually k.follows, h.analytic.eventually_analyticAt]
    with w hf hg han s hs hD hw
  obtain ⟨hm, h₁⟩ := hf s hs hD hw
  obtain ⟨hm', h₂⟩ := hg s hs hD hm
  refine ⟨hm', fun U ho hu => ?_⟩
  filter_upwards [h₁ U ho hu, han.continuousAt.tendsto.eventually (h₂ U ho hu)] with u h₁' h₂' hmem
  exact (h₁' hmem).trans (h₂' (h₁' hmem).stop.1)

end Dulac.Surface
