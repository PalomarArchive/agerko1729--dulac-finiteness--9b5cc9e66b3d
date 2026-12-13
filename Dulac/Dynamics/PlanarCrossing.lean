module

public import Dulac.Dynamics.Crossing
public import Dulac.Geometry.Nesting

@[expose] public section

/-!
# One crossing in the plane (Lemma 8.2(i))
-/

namespace Dulac

open Set

theorem Geometry.Jordan.separatedSides {s : Set Plane} (hs : Geometry.Jordan s) :
    SeparatedSides s (Geometry.inside s) (Geometry.outside s) := by
  obtain ⟨x, hx⟩ := hs.nonempty_frontier_inside
  obtain ⟨y, hy⟩ := hs.nonempty_frontier_outside
  exact ⟨hs.inside_props.1, hs.outside_props.1, Geometry.disjoint_sides _,
    Geometry.inside_union_outside _, ⟨x, hx.1, hs.frontier_inside hx⟩,
    ⟨y, hy.1, hs.frontier_outside hy⟩⟩

/-- A planar periodic orbit of a continuously differentiable field
meets a transverse arc at most once. -/
theorem IsPeriodicOrbit.one_crossing {X : Plane → Plane} {s : Set Plane}
    (hs : IsPeriodicOrbit X s) (hX : ContDiff ℝ 1 X) {σ v : ℝ → Plane}
    {I : Set ℝ} (hI : I.OrdConnected)
    (hd : ∀ t ∈ I, HasDerivAt σ (v t) t) (hv : ContinuousOn v I)
    (htr : ∀ t ∈ I, det (X (σ t)) (v t) ≠ 0) : (I ∩ σ ⁻¹' s).Subsingleton := by
  have hJ : Geometry.Jordan s := hs.homeomorphic_circle hX.locallyLipschitz
  exact hJ.separatedSides.one_crossing_of_transverse hX hs hI hd hv htr

theorem IsPeriodicOrbit.one_crossing_image {X : Plane → Plane} {s : Set Plane}
    (hs : IsPeriodicOrbit X s) (hX : ContDiff ℝ 1 X) {σ v : ℝ → Plane}
    {I : Set ℝ} (hI : I.OrdConnected)
    (hd : ∀ t ∈ I, HasDerivAt σ (v t) t) (hv : ContinuousOn v I)
    (htr : ∀ t ∈ I, det (X (σ t)) (v t) ≠ 0) : (s ∩ σ '' I).Subsingleton := by
  rintro _ ⟨hx, a, ha, rfl⟩ _ ⟨hy, b, hb, rfl⟩
  exact congrArg σ (hs.one_crossing hX hI hd hv htr ⟨ha, hx⟩ ⟨hb, hy⟩)

end Dulac
