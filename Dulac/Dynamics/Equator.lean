module

public import Dulac.Dynamics.Invariant
public import Dulac.Geometry.Hemisphere

@[expose] public section

/-!
# Limits cannot cross the equator (Lemma 7.7)
-/

namespace Dulac.Geometry

open Set Filter TopologicalSpace
open scoped Topology

variable {P Q : Poly}

/-- A Hausdorff limit of periodic orbits in the upper hemisphere stays
in the closed upper hemisphere. Its trajectories are complete in the
limit set, and along the equator the normal velocity must vanish. -/
theorem Form.limit_upper (w : Form P Q)
    {K : ℕ → NonemptyCompacts Space} {G : NonemptyCompacts Space}
    (ht : Tendsto K atTop (𝓝 G)) (hp : ∀ i, IsPeriodicOrbit w.velocity (K i))
    (hu : ∀ i, (K i : Set Space) ⊆ upper) :
    (G : Set Space) ⊆ {v ∈ sphere | 0 ≤ v.2.2} ∧ OrbitInvariant w.velocity G ∧
      ∀ v ∈ G, v.2.2 = 0 → (w.velocity v).2.2 = 0 := by
  let z : Space →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hclosed : IsClosed {v ∈ sphere | 0 ≤ v.2.2} :=
    isCompact_sphere.isClosed.inter (isClosed_le continuous_const z.continuous)
  have hG := Hausdorff.subset_closed ht hclosed
    (fun i v hv => ⟨(hu i hv).1, (hu i hv).2.le⟩)
  have hi : OrbitInvariant w.velocity G :=
    Hausdorff.orbitInvariant ht isCompact_sphere
      (w.analytic_velocity.continuousOn.mono (subset_univ sphere))
      (fun i v hv => (hu i hv).1) (fun i => (hp i).orbitInvariant)
  refine ⟨hG, hi, fun v hv hvz => hi.velocity_tangent hv z.hasFDerivAt ?_⟩
  intro v' hv'
  change v.2.2 ≤ v'.2.2
  rw [hvz]
  exact (hG hv').2

end Dulac.Geometry
