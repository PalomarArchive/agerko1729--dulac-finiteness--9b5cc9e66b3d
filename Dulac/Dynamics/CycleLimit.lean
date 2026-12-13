module

public import Dulac.Dynamics.Nontrapping

@[expose] public section

/-!
# Shape of a Hausdorff limit of cycles

This reduction combines the dynamical parts of Lemmas 7.6, 8.2 and 8.9.
Its geometric inputs are single-crossing transverse sections at regular
points and cone charts at singular points of the limit.
-/

namespace Dulac.Hausdorff

open Set Filter TopologicalSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : E → E} {C : Set E} {K : ℕ → NonemptyCompacts E} {G : NonemptyCompacts E}

/-- An isolated orbit cannot itself be the limit of a sequence of
distinct periodic orbits. -/
theorem not_isolated (ht : Tendsto K atTop (𝓝 G)) (hi : Function.Injective K)
    (hp : ∀ i, IsPeriodicOrbit X (K i)) (hm : ∀ i, (K i : Set E) ⊆ C)
    {U : Set E} (ho : IsOpen U) (hs : (G : Set E) ⊆ U) :
    ∃ s, IsPeriodicOrbit X s ∧ s ⊆ C ∩ U ∧ s ≠ (G : Set E) := by
  have he : ∀ᶠ i in atTop, (K i : Set E) ⊆ U :=
    ht ((NonemptyCompacts.isOpen_subsets_of_isOpen ho).mem_nhds hs)
  obtain ⟨n, hn⟩ := eventually_atTop.mp he
  by_cases heq : (K n : Set E) = G
  · refine ⟨K (n + 1), hp _, subset_inter (hm _) (hn (n + 1) (Nat.le_succ n)), ?_⟩
    intro h
    exact (Nat.lt_succ_self n).ne (hi (NonemptyCompacts.ext (heq.trans h.symm)))
  · exact ⟨K n, hp _, subset_inter (hm _) (hn n le_rfl), heq⟩

theorem not_limitCycle (ht : Tendsto K atTop (𝓝 G)) (hi : Function.Injective K)
    (hp : ∀ i, IsPeriodicOrbit X (K i)) : ¬IsLimitCycle X G := by
  rintro ⟨_, U, ho, hs, hu⟩
  obtain ⟨s, hper, hsub, hne⟩ := not_isolated ht hi hp (fun _ => subset_univ _) ho hs
  exact hne (hu s hper (hsub.trans inter_subset_right))

theorem not_singleton_at_coneChart (ht : Tendsto K atTop (𝓝 G)) (hX : LocallyLipschitz X)
    (hp : ∀ i, IsPeriodicOrbit X (K i)) (hm : ∀ i, (K i : Set E) ⊆ C)
    {x : E} (hx : HasConeChart X C x) : (G : Set E) ≠ {x} := by
  intro h
  obtain ⟨U, hU, hu⟩ := hx.excludes_periodic hX
  have hs : (G : Set E) ⊆ interior U := by
    rw [h, singleton_subset_iff]
    exact mem_interior_iff_mem_nhds.mpr hU
  have he : ∀ᶠ i in atTop, (K i : Set E) ⊆ interior U :=
    ht ((NonemptyCompacts.isOpen_subsets_of_isOpen isOpen_interior).mem_nhds hs)
  obtain ⟨i, hi⟩ := he.exists
  exact hu _ (hp i) (subset_inter (hm i) (hi.trans interior_subset))

/-- If each regular point admits a section crossed at most once by
each periodic orbit and all zeros in the limit have cone charts, the
limit is either a periodic orbit or a finite connected graph. -/
theorem periodic_or_graph (ht : Tendsto K atTop (𝓝 G))
    (hC : IsCompact C) (hX : LocallyLipschitz X)
    (hp : ∀ i, IsPeriodicOrbit X (K i)) (hm : ∀ i, (K i : Set E) ⊆ C)
    (hf : {x ∈ (G : Set E) | X x = 0}.Finite)
    (hchart : ∀ x ∈ G, X x = 0 → HasConeChart X C x)
    (hcross : ∀ x ∈ G, X x ≠ 0 → ∃ S : Set E, x ∈ S ∧
      (∀ y ∈ (G : Set E) ∩ S, ContainsTransversalAt X C S y) ∧
      ∀ i, ((K i : Set E) ∩ S).Subsingleton) :
    IsPeriodicOrbit X G ∨ IsOrbitGraph X G := by
  have hG := subset_closed ht hC.isClosed hm
  have hc := connected ht (fun i => (hp i).isConnected)
  have hI (i : ℕ) := (hp i).orbitInvariant
  have hi := orbitInvariant ht hC hX.continuous.continuousOn hm hI
  have hs : SinglePlaque X G := by
    apply hi.singlePlaque hC hG hX
    intro x hx hn
    obtain ⟨S, hxS, htr, hsingle⟩ := hcross x hx hn
    exact ⟨S, hxS, htr x ⟨hx, hxS⟩, single_crossing ht hC hX hm hI htr hsingle⟩
  rcases hs.trichotomy hX hi G.isCompact hc hf (noSmallLoops_of_coneCharts hG hchart) with
    ⟨x, hz, h⟩ | horb
  · have hx : x ∈ (G : Set E) := h.symm ▸ mem_singleton x
    exact (not_singleton_at_coneChart ht hX hp hm (hchart x hx hz) h).elim
  · exact horb

end Dulac.Hausdorff
