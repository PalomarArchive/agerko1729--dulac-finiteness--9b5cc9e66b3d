module

public import Dulac.Geometry.Compactification
public import Dulac.Geometry.Charts
public import Dulac.Geometry.Family
public import Dulac.Dynamics.Equator

@[expose] public section

/-!
# From infinitely many limit cycles to one spherical limit (§§7–8.1)

The monotone affine family is retained when extracting a Hausdorff limit
on the sphere. This allows us to use the annuli between selected cycles
even if the limit meets the equator.
-/

namespace Dulac.Geometry

open Set Function Filter TopologicalSpace
open scoped Topology

variable {P Q : Poly}

/-- Geometric data prior to resolution of singularities. -/
structure Accumulation (w : Form P Q) where
  cycles : ℕ → Set Plane
  nested : Nested (field P Q) cycles
  lifted : ℕ → NonemptyCompacts Space
  lift_eq : ∀ i, (lifted i : Set Space) = embed '' cycles i
  limit : NonemptyCompacts Space
  converges : Tendsto lifted atTop (𝓝 limit)
  connected : IsConnected (limit : Set Space)
  inClosure : (limit : Set Space) ⊆ {v ∈ sphere | 0 ≤ v.2.2}
  invariant : OrbitInvariant w.velocity limit
  tangent : ∀ v ∈ limit, v.2.2 = 0 → (w.velocity v).2.2 = 0

variable {w : Form P Q}

theorem Accumulation.lifted_cycle (a : Accumulation w) (i : ℕ) :
    (a.lifted i : Set Space) ∈ w.upperCycles := by
  rw [a.lift_eq]
  exact w.cycle_embed (a.nested.cycle i)

theorem Accumulation.injective (a : Accumulation w) : Injective a.lifted := by
  intro i j he
  apply a.nested.inj
  apply embed_injective.image_injective
  rw [← a.lift_eq, ← a.lift_eq, he]

theorem Form.accumulation (w : Form P Q) (hr : IsRelPrime P Q)
    (h : (limitCycles (field P Q)).Infinite) : Nonempty (Accumulation w) := by
  obtain ⟨C, hc⟩ := exists_nested (contDiff_field P Q) (finite_affine_zeros hr) h
  have hu (i : ℕ) : embed '' C i ∈ w.upperCycles := w.cycle_embed (hc.cycle i)
  have hp (i : ℕ) : IsPeriodicOrbit w.velocity (embed '' C i) := (hu i).1.1
  let K (i : ℕ) : NonemptyCompacts Space :=
    ⟨⟨embed '' C i, (hp i).isCompact⟩, (hp i).isConnected.nonempty⟩
  obtain ⟨G, _, φ, hφ, ht⟩ := Hausdorff.exists_subseq (K := K) isCompact_sphere
    (fun i => (hu i).1.2.1)
  have hcG := Hausdorff.connected ht (fun i => (hp (φ i)).isConnected)
  obtain ⟨hG, hI, hz⟩ := w.limit_upper ht (fun i => hp (φ i)) (fun i => (hu (φ i)).2)
  exact ⟨⟨C ∘ φ, hc.subseq hφ, K ∘ φ, fun _ => rfl, G, ht, hcG, hG, hI, hz⟩⟩

/-- This implication leaves exclusion of the spherical accumulation as an
explicit premise. Compactness alone cannot exclude such a limit. -/
theorem dulacFiniteness_of_no_accumulation
    (h : ∀ (P Q : Poly), IsRelPrime P Q → ∀ w : Form P Q, Accumulation w → False) :
    DulacFiniteness := by
  apply dulacFiniteness_of_relPrime
  intro P Q hr
  by_contra hinf
  obtain ⟨w⟩ := form_exists hr.ne_zero_or_ne_zero
  obtain ⟨a⟩ := w.accumulation hr hinf
  exact h P Q hr w a

end Dulac.Geometry
