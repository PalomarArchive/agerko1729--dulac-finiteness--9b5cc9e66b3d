module

public import Dulac.Geometry.Jordan
public import Dulac.Geometry.Avoid
public import Dulac.Dynamics.Turning

@[expose] public section

/-!
# An enclosed zero and nested interiors (§8.1)

Instead of computing the index exactly, we use the fact that the tangent
cannot have a periodic angle lift. If every zero were in the unbounded
component, the avoidance map would give a nonvanishing extension of the
velocity from the orbit to the plane.
-/

namespace Dulac.Geometry

open Set Function Bornology

variable {s t A : Set Plane}

theorem inside_union_outside (s : Set Plane) : inside s ∪ outside s = sᶜ := by
  ext x
  simp only [inside, outside, mem_union, mem_ofPred_eq]
  tauto

theorem disjoint_sides (s : Set Plane) : Disjoint (inside s) (outside s) :=
  disjoint_left.mpr fun _ hx hy => hy.2 hx.2

theorem inside_union_curve (s : Set Plane) : inside s ∪ s = (outside s)ᶜ := by
  ext x
  simp only [inside, outside, mem_union, mem_ofPred_eq, mem_compl_iff]
  tauto

theorem outside_union_curve (s : Set Plane) : outside s ∪ s = (inside s)ᶜ := by
  ext x
  simp only [inside, outside, mem_union, mem_ofPred_eq, mem_compl_iff]
  tauto

theorem Jordan.which_side (hs : Jordan s) (hA : IsPreconnected A) (hd : Disjoint A s) :
    A ⊆ inside s ∨ A ⊆ outside s := by
  apply hA.subset_or_subset hs.inside_props.1 hs.outside_props.1 (disjoint_sides s)
  rw [inside_union_outside]
  exact fun _ hx => disjoint_left.mp hd hx

theorem Jordan.closure_inside (hs : Jordan s) : closure (inside s) ⊆ inside s ∪ s :=
  closure_minimal subset_union_left (by rw [inside_union_curve]; exact hs.outside_props.1.isClosed_compl)

theorem Jordan.closure_outside (hs : Jordan s) : closure (outside s) ⊆ outside s ∪ s :=
  closure_minimal subset_union_left (by rw [outside_union_curve]; exact hs.inside_props.1.isClosed_compl)

theorem Jordan.frontier_inside (hs : Jordan s) : frontier (inside s) ⊆ s := by
  intro x hx
  exact (hs.closure_inside hx.1).resolve_left (fun h => hx.2 (hs.inside_props.1.interior_eq.symm ▸ h))

theorem Jordan.frontier_outside (hs : Jordan s) : frontier (outside s) ⊆ s := by
  intro x hx
  exact (hs.closure_outside hx.1).resolve_left (fun h => hx.2 (hs.outside_props.1.interior_eq.symm ▸ h))

theorem Jordan.nonempty_frontier_inside (hs : Jordan s) : (frontier (inside s)).Nonempty := by
  obtain ⟨x, hx⟩ := hs.connected.nonempty
  exact nonempty_frontier_iff.mpr ⟨hs.inside_props.2.1.nonempty, fun he =>
    (show x ∈ inside s from he.symm ▸ mem_univ x).1 hx⟩

theorem Jordan.nonempty_frontier_outside (hs : Jordan s) : (frontier (outside s)).Nonempty := by
  obtain ⟨x, hx⟩ := hs.connected.nonempty
  exact nonempty_frontier_iff.mpr ⟨hs.outside_props.2.1.nonempty, fun he =>
    (show x ∈ outside s from he.symm ▸ mem_univ x).1 hx⟩

theorem Jordan.compact_region (hs : Jordan s) : IsCompact (inside s ∪ s) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · rw [inside_union_curve]
    exact hs.outside_props.1.isClosed_compl
  · exact hs.inside_props.2.2.union hs.compact.isBounded

/-- If t lies inside s, the entire outside of s, including s itself,
lies outside t. Consequently the closed interior of t lies inside s. -/
theorem Jordan.region_subset (hs : Jordan s) (ht : Jordan t) (h : t ⊆ inside s) :
    inside t ∪ t ⊆ inside s := by
  have hd : Disjoint (outside s) t := (disjoint_sides s).symm.mono_right h
  have hoo : outside s ⊆ outside t :=
    (ht.which_side hs.outside_props.2.1.isPreconnected hd).resolve_left
      fun hi => hs.outside_props.2.2 (ht.inside_props.2.2.subset hi)
  have hst : Disjoint s t := disjoint_left.mpr (fun _ hx hy => (h hy).1 hx)
  obtain ⟨b, hb⟩ := hs.nonempty_frontier_outside
  have hbs := hs.frontier_outside hb
  have hbo : b ∈ outside t :=
    (ht.closure_outside (closure_mono hoo hb.1)).resolve_right (disjoint_left.mp hst hbs)
  have hso : s ⊆ outside t := (ht.which_side hs.connected.isPreconnected hst).resolve_left
    (fun hi => disjoint_left.mp (disjoint_sides t) (hi hbs) hbo)
  rw [inside_union_curve]
  have he : (inside s)ᶜ ⊆ outside t := by
    rw [← outside_union_curve]
    exact union_subset hoo hso
  simpa using compl_subset_compl.mpr he

theorem Jordan.inside_strict (hs : Jordan s) (ht : Jordan t) (h : t ⊆ inside s) :
    inside t ⊂ inside s := by
  obtain ⟨b, hb⟩ := ht.connected.nonempty
  exact ssubset_of_subset_of_ne (subset_union_left.trans (hs.region_subset ht h))
    fun he => (show b ∈ inside t from he.symm ▸ h hb).1 hb

/-- Disjoint Jordan curves whose interiors overlap are strictly nested. -/
theorem Jordan.nested (hs : Jordan s) (ht : Jordan t) (hd : Disjoint s t)
    (h : (inside s ∩ inside t).Nonempty) : s ⊆ inside t ∨ t ⊆ inside s := by
  rcases ht.which_side hs.connected.isPreconnected hd with hi | ho
  · exact Or.inl hi
  rcases hs.which_side ht.connected.isPreconnected hd.symm with hi | ho'
  · exact Or.inr hi
  obtain ⟨x, hx, hx'⟩ := h
  have hh : inside s ⊆ inside t :=
    (ht.which_side hs.inside_props.2.1.isPreconnected ((disjoint_sides s).mono_right ho')).resolve_right
      (fun hi => disjoint_left.mp (disjoint_sides t) hx' (hi hx))
  obtain ⟨b, hb⟩ := hs.nonempty_frontier_inside
  have hbs := hs.frontier_inside hb
  have hbc := ht.closure_inside (closure_mono hh hb.1)
  rw [inside_union_curve] at hbc
  exact (hbc (ho hbs)).elim

/-- Index consequence needed in §8.1, for fields with finite zero sets. -/
theorem enclosed_zero {X : Plane → Plane} (hX : ContDiff ℝ 1 X)
    (hZ : {x | X x = 0}.Finite) (hs : IsPeriodicOrbit X s) :
    ∃ x ∈ inside s, X x = 0 := by
  by_contra! h
  have reach : ∀ x ∈ {x | X x = 0}, ReachableFromInfinity s x := by
    intro x hx
    have hxs : x ∈ sᶜ := fun he => hs.ne_zero hX he hx
    exact ⟨connectedComponentIn sᶜ x, hs.isCompact.isClosed.isOpen_compl.connectedComponentIn,
      isPreconnected_connectedComponentIn, connectedComponentIn_subset _ _,
      fun hb => h x ⟨hxs, hb⟩ hx, mem_connectedComponentIn hxs⟩
  obtain ⟨f, hf, he, hn⟩ := avoid_finite hs.isCompact.isBounded hZ reach
  exact hs.no_nonvanishing_extension hX (hX.continuous.comp hf) hn (fun _ hx => congrArg X (he hx))

end Dulac.Geometry
