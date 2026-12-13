module

public import Dulac.Dynamics.Circle
public import JordanPick.JordanCurve

@[expose] public section

/-!
# Bounded and unbounded complementary components (§8.1)

We transport the two-component form of the Jordan curve theorem from
JordanPick's Euclidean plane to Cartesian product coordinates.
-/

namespace Dulac.Geometry

open Set Function Bornology

abbrev Jordan (s : Set Plane) := Nonempty (Circle ≃ₜ s)

def inside (s : Set Plane) :=
  {x ∈ sᶜ | IsBounded (connectedComponentIn sᶜ x)}

def outside (s : Set Plane) :=
  {x ∈ sᶜ | ¬ IsBounded (connectedComponentIn sᶜ x)}

noncomputable def toEuclid : Plane ≃L[ℝ] JordanCurve.Plane :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm

variable {s : Set Plane}

theorem Jordan.components (hs : Jordan s) :
    ∃ a ∈ inside s, ∃ b ∈ outside s,
      inside s = connectedComponentIn sᶜ a ∧ outside s = connectedComponentIn sᶜ b := by
  obtain ⟨e⟩ := hs
  let f := toEuclid.toHomeomorph
  let g := JordanCurve.Arcs.circleHomeoSphere.symm.trans e
  let r := f ∘ Subtype.val ∘ g
  have hc : Continuous r := f.continuous.comp (continuous_subtype_val.comp g.continuous)
  have hi : Injective r := f.injective.comp (Subtype.val_injective.comp g.injective)
  have hs : range r = f '' s := by
    rw [show r = f ∘ Subtype.val ∘ g from rfl, range_comp, g.surjective.range_comp]
    simp
  have hf : f '' sᶜ = (range r)ᶜ := by rw [hs, f.image_compl]
  have hm {x : Plane} (hx : x ∈ sᶜ) : f x ∈ (range r)ᶜ := hf ▸ mem_image_of_mem _ hx
  have he {x : Plane} (hx : x ∈ sᶜ) :
      f '' connectedComponentIn sᶜ x = connectedComponentIn (range r)ᶜ (f x) := by
    rw [f.image_connectedComponentIn hx, hf]
  have hb {x : Plane} (hx : x ∈ sᶜ) :
      IsBounded (connectedComponentIn sᶜ x) ↔
        IsBounded (connectedComponentIn (range r)ᶜ (f x)) := by
    rw [← he hx]
    constructor
    · exact toEuclid.toContinuousLinearMap.lipschitzWith.isBounded_image
    · intro h
      have hu : IsBounded (f.symm '' (f '' connectedComponentIn sᶜ x)) :=
        toEuclid.symm.toContinuousLinearMap.lipschitzWith.isBounded_image h
      rwa [f.image_symm, f.preimage_image] at hu
  have br := JordanCurve.Brouwer.brouwerFPT
  obtain ⟨a', ha', haB⟩ := JordanCurve.step_A_exists_bounded br hc hi
  obtain ⟨b', hb', hbB⟩ := JordanCurve.exists_unbounded_component r hc
  rw [← hf] at ha' hb'
  obtain ⟨a, ha, rfl⟩ := ha'
  obtain ⟨b, hbo, rfl⟩ := hb'
  have ha₀ := (hb ha).mpr haB
  have hb₀ := mt (hb hbo).mp hbB
  refine ⟨a, ⟨ha, ha₀⟩, b, ⟨hbo, hb₀⟩, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨hx, hxb⟩
      have eq := JordanCurve.step_B_bounded_unique br hc hi _ (hm hx) _ (hm ha)
        ((hb hx).mp hxb) haB
      rw [← he hx, ← he ha] at eq
      have eq' := f.injective.image_injective eq
      exact eq' ▸ mem_connectedComponentIn hx
    · intro hx
      exact ⟨connectedComponentIn_subset _ _ hx, connectedComponentIn_eq hx ▸ ha₀⟩
  · ext x
    constructor
    · rintro ⟨hx, hxb⟩
      have eq := JordanCurve.unbounded_component_unique r hc (mt (hb hx).mpr hxb) hbB
      rw [← he hx, ← he hbo] at eq
      have eq' := f.injective.image_injective eq
      exact eq' ▸ mem_connectedComponentIn hx
    · intro hx
      exact ⟨connectedComponentIn_subset _ _ hx, connectedComponentIn_eq hx ▸ hb₀⟩

theorem Jordan.compact (hs : Jordan s) : IsCompact s := by
  obtain ⟨e⟩ := hs
  exact isCompact_iff_compactSpace.mpr e.compactSpace

theorem Jordan.connected (hs : Jordan s) : IsConnected s := by
  obtain ⟨e⟩ := hs
  have h := isConnected_range (continuous_subtype_val.comp e.continuous)
  rw [e.surjective.range_comp] at h
  simpa using h

theorem Jordan.inside_props (hs : Jordan s) :
    IsOpen (inside s) ∧ IsConnected (inside s) ∧ IsBounded (inside s) := by
  obtain ⟨a, ha, b, _, hi, _⟩ := hs.components
  rw [hi]
  exact ⟨hs.compact.isClosed.isOpen_compl.connectedComponentIn,
    isConnected_connectedComponentIn_iff.mpr ha.1, ha.2⟩

theorem Jordan.outside_props (hs : Jordan s) :
    IsOpen (outside s) ∧ IsConnected (outside s) ∧ ¬ IsBounded (outside s) := by
  obtain ⟨a, _, b, hb, _, ho⟩ := hs.components
  rw [ho]
  exact ⟨hs.compact.isClosed.isOpen_compl.connectedComponentIn,
    isConnected_connectedComponentIn_iff.mpr hb.1, hb.2⟩

end Dulac.Geometry
