module

public import Dulac.Dynamics.SurfaceSection
public import Dulac.Dynamics.SurfacePassage
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section

/-!
# No accumulation on a regular periodic orbit of the extended surface

The analytic continuation of the return equation is defined on both
sides of the section. Points on a selected isolated orbit have open
physical neighbourhoods along the section. This is sufficient for
excluding the case where that equation vanishes identically.
-/

namespace Dulac.Surface

open Set Filter Function TopologicalSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {X : E → E} {D S s : Set E} {x : E}

namespace SectionAt

variable (A : SectionAt X D S x)

omit [CompleteSpace E] in
/-- Any return condition which yields closed trajectories close to
an isolated orbit has isolated solutions at its section crossing.
This implication also applies to nonanalytic return conditions. -/
theorem eventually_isolated (hX : Continuous X) :
    ∀ᶠ a in 𝓝 0, ∀ K ∈ limitCyclesIn X D, A.arc a ∈ K → ∀ R : ℝ → Prop,
      (∀ U, IsOpen U → K ⊆ U → ∀ᶠ b in 𝓝 a, A.arc b ∈ D → R b →
        Runs X (D ∩ U) (A.arc b) (A.arc b)) →
      ∀ᶠ b in 𝓝 a, R b → b = a := by
  have hn : ∀ᶠ a in 𝓝 0, X (A.arc a) ≠ 0 :=
    (hX.continuousAt.comp A.arc_an.continuousAt).eventually_ne
      (by simpa only [comp_apply,A.base] using A.regular)
  filter_upwards [hn.eventually_nhds,A.maps.eventually_nhds] with a hne hm K hK ha R hR
  obtain ⟨hp,hsub,U,ho,hu,huniq⟩ := hK
  obtain ⟨hS,hcoord,hphys⟩ := hm.self_of_nhds
  filter_upwards [hR U ho hu, hphys (hsub ha), hne, hm] with b hr hb hreg hmaps hroot
  obtain ⟨L,hL,hLU,hb'⟩ := (hr hb hroot).closed hreg
  have he := huniq L hL (hLU.trans inter_subset_left) (hLU.trans inter_subset_right)
  have hsame := A.single K hp hsub ⟨he ▸ hb',hmaps.1⟩ ⟨ha,hS⟩
  exact hmaps.2.1.symm.trans ((congrArg A.coord hsame).trans hcoord)

include A in
theorem returns (h : Atlas X D) (hp : IsPeriodicOrbit X s) (hs : s ⊆ closure D) (hx : x ∈ s) :
    ∃ f, Transition X D x x f ∧
      ∀ᶠ y in 𝓝 x, y ∈ S → ∀ K, IsPeriodicOrbit X K → K ⊆ D → y ∈ K → f y = y := by
  obtain ⟨γ,hd,⟨T,hT,hper⟩,_,rfl⟩ := hp
  obtain ⟨t,ht⟩ := hx
  have he := (hper t).trans ht
  obtain ⟨f,hf,hret⟩ := h.event hd (fun t => hs (mem_range_self t)) (lt_add_of_pos_right t hT)
    (g := A.height) (by rw [he]; exact A.height_an) (by rw [he]; exact A.tr)
  rw [ht,he] at hf hret
  have hft : Tendsto f (𝓝 x) (𝓝 x) := by simpa only [hf.base] using hf.analytic.continuousAt.tendsto
  refine ⟨f,hf,?_⟩
  filter_upwards [hf.follows,hret,hft.eventually A.level] with y hy heq hloc hm K hK hsub hmem
  exact A.single K hK hsub ⟨(hy K hK hsub hmem).1,hloc heq⟩ ⟨hmem,hm⟩

include A in
theorem no_nearby (h : Atlas X D) (hX : Continuous X)
    (hp : IsPeriodicOrbit X s) (hs : s ⊆ closure D) (hx : x ∈ s) :
    ∀ᶠ y in 𝓝 x, y ∈ S → ∀ K ∈ limitCyclesIn X D, y ∈ K → y = x := by
  obtain ⟨f,hf,hfix⟩ := A.returns h hp hs hx
  have han := hf.analytic.comp_of_eq A.arc_an A.base
  have ht : Tendsto A.arc (𝓝 0) (𝓝 x) := by simpa only [A.base] using A.arc_an.continuousAt.tendsto
  have hsec : ∀ᶠ a in 𝓝 0, ∀ K ∈ limitCyclesIn X D, A.arc a ∈ K → a = 0 := by
    rcases han.eventually_eq_or_eventually_ne A.arc_an with he | he
    · filter_upwards [he.eventually_nhds,A.eventually_isolated hX,ht.eventually hf.follows,
        A.arc_an.eventually_analyticAt] with a ha hi hh han' K hK hm
      obtain ⟨_,htracks⟩ := hh K hK.1 hK.2.1 hm
      have hr : ∀ᶠ b in 𝓝 a, f (A.arc b) = A.arc b → b = a := by
        apply hi K hK hm
        intro U ho hu
        filter_upwards [han'.continuousAt.tendsto.eventually (htracks U ho hu)] with b hb hphys hclose
        simpa only [hclose] using hb hphys
      obtain ⟨b,⟨hb,hb'⟩,hne⟩ := (((ha.and hr).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := {a}ᶜ))).exists
      exact (hne (hb' hb)).elim
    · filter_upwards [eventually_nhdsWithin_iff.mp he, ht.eventually hfix, A.maps]
        with a ha hf' hm K hK hmem
      by_contra hn
      exact ha hn (hf' hm.1 K hK.1 hK.2.1 hmem)
  have hct : Tendsto A.coord (𝓝 x) (𝓝 0) := A.coord_base ▸ A.coord_an.continuousAt.tendsto
  filter_upwards [hct.eventually hsec] with y hy hm K hK hmem
  have he := A.covers y hm (subset_closure (hK.2.1 hmem))
  have hz := hy K hK (he.symm ▸ hmem)
  rw [← he,hz,A.base]

end SectionAt

theorem not_periodic_at_section {K : ℕ → NonemptyCompacts E} {G : NonemptyCompacts E}
    (ht : Tendsto K atTop (𝓝 G)) (hi : Injective K) (hX : LocallyLipschitz X)
    (hC : IsCompact (closure D)) (ha : Atlas X D)
    (hK : ∀ i, (K i : Set E) ∈ limitCyclesIn X D) (hx : x ∈ G)
    (A : SectionAt X D S x) : ¬IsPeriodicOrbit X G := by
  intro hp
  have hsub (i : ℕ) := (hK i).2.1.trans subset_closure
  have hG := Hausdorff.subset_closed ht isClosed_closure hsub
  have he := Hausdorff.eventually_meets ht hC hX hsub (fun i => (hK i).1.orbitInvariant)
    hx (A.transversal x A.mem (hG hx)) (A.no_nearby ha hX.continuous hp hG hx)
  have heq : ∀ᶠ i in atTop, K i = G := by
    filter_upwards [he] with i hm
    obtain ⟨y,hy,hloc,hS⟩ := hm
    have he := hloc hS _ (hK i) hy
    exact NonemptyCompacts.ext ((hK i).1.eq_of_meet hp hX ⟨y,hy,he.symm ▸ hx⟩)
  obtain ⟨i,h⟩ := eventually_atTop.mp heq
  exact (Nat.lt_succ_self i).ne (hi ((h i le_rfl).trans (h _ (Nat.le_succ i)).symm))

end Dulac.Surface
