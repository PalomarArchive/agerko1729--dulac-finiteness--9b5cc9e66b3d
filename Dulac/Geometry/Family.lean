module

public import Dulac.Geometry.Nesting
public import Mathlib.Order.OrderIsoNat

@[expose] public section

/-! # Selection of a monotone family and zero-free annuli (§8.1) -/

namespace Dulac.Geometry

open Set Function

def enclosed (X : Plane → Plane) (s : Set Plane) := {z ∈ inside s | X z = 0}

def annulus (s t : Set Plane) := (inside t ∪ t) \ inside s

variable {X : Plane → Plane} {s t : Set Plane}

theorem annulus_props (hX : ContDiff ℝ 1 X) (hs : IsPeriodicOrbit X s)
    (ht : IsPeriodicOrbit X t) (h : s ⊆ inside t) (he : enclosed X s = enclosed X t) :
    IsCompact (annulus s t) ∧ s ∪ t ⊆ annulus s t ∧ ∀ z ∈ annulus s t, X z ≠ 0 := by
  have hj : Jordan s := hs.homeomorphic_circle hX.locallyLipschitz
  have hk : Jordan t := ht.homeomorphic_circle hX.locallyLipschitz
  refine ⟨hk.compact_region.diff hj.inside_props.1, ?_, ?_⟩
  · rintro z (hz | hz)
    · exact ⟨Or.inl (h hz), fun hh => hh.1 hz⟩
    · exact ⟨Or.inr hz, fun hh => (hk.region_subset hj h (Or.inl hh)).1 hz⟩
  · rintro z ⟨hz | hz, hnot⟩ hz0
    · have hm : z ∈ enclosed X s := he.symm ▸ (show z ∈ enclosed X t from ⟨hz, hz0⟩)
      exact hnot hm.1
    · exact ht.ne_zero hX hz hz0

/-- A monotone family of pairwise distinct limit cycles, all enclosing
precisely the same nonempty set of equilibria. -/
structure Nested (X : Plane → Plane) (C : ℕ → Set Plane) : Prop where
  cycle : ∀ i, IsLimitCycle X (C i)
  inj : Injective C
  same : ∀ i j, enclosed X (C i) = enclosed X (C j)
  inhabited : ∀ i, (enclosed X (C i)).Nonempty
  ordered : (∀ i j, i < j → C i ⊆ inside (C j)) ∨ (∀ i j, i < j → C j ⊆ inside (C i))

theorem Nested.subseq {C : ℕ → Set Plane} (h : Nested X C) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Nested X (C ∘ φ) :=
  ⟨fun i => h.cycle (φ i), h.inj.comp hφ.injective, fun i j => h.same (φ i) (φ j),
    fun i => h.inhabited (φ i), h.ordered.imp
      (fun hf _ _ hij => hf _ _ (hφ hij)) (fun hf _ _ hij => hf _ _ (hφ hij))⟩

theorem exists_nested (hX : ContDiff ℝ 1 X) (hZ : {x | X x = 0}.Finite)
    (h : (limitCycles X).Infinite) : ∃ C, Nested X C := by
  classical
  have he : (enclosed X '' limitCycles X).Finite := by
    refine hZ.powerset.subset ?_
    rintro _ ⟨s, _, rfl⟩ x hx
    exact hx.2
  have hf : ∃ Z, (limitCycles X ∩ enclosed X ⁻¹' {Z}).Infinite := by
    by_contra! hn
    exact h (Finite.of_finite_fibers (enclosed X) he (fun z _ => hn z))
  obtain ⟨Z, hE⟩ := hf
  let f := hE.natEmbedding _
  let C := fun i => (f i).val
  have hm (i) : IsLimitCycle X (C i) := (f i).property.1
  have heq (i) : enclosed X (C i) = Z := (f i).property.2
  have hinj : Injective C := Subtype.val_injective.comp f.injective
  have hne (i) : (enclosed X (C i)).Nonempty := enclosed_zero hX hZ (hm i).1
  have hj (i) : Jordan (C i) := (hm i).1.homeomorphic_circle hX.locallyLipschitz
  have hnest {i j : ℕ} (hij : i ≠ j) : C i ⊆ inside (C j) ∨ C j ⊆ inside (C i) := by
    have hd : Disjoint (C i) (C j) := disjoint_left.mpr fun x hi hj' =>
      hij (hinj ((hm i).1.eq_of_meet (hm j).1 hX.locallyLipschitz ⟨x, hi, hj'⟩))
    obtain ⟨z, hzi⟩ := hne i
    have hzj : z ∈ enclosed X (C j) := by rwa [heq j, ← heq i]
    exact (hj i).nested (hj j) hd ⟨z, hzi.1, hzj.1⟩
  obtain ⟨g, hg⟩ := exists_increasing_or_nonincreasing_subseq (· < ·) (fun i => inside (C i))
  refine ⟨C ∘ g, fun i => hm (g i), hinj.comp g.injective,
    fun i j => (heq _).trans (heq _).symm, fun i => hne (g i), ?_⟩
  rcases hg with ha | ha
  · left
    intro i j hij
    exact (hnest (g.injective.ne hij.ne)).resolve_right
      fun h => lt_asymm (ha i j hij) ((hj _).inside_strict (hj _) h)
  · right
    intro i j hij
    exact (hnest (g.injective.ne hij.ne)).resolve_left
      fun h => ha i j hij ((hj _).inside_strict (hj _) h)

end Dulac.Geometry
