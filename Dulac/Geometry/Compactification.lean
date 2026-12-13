module

public import Dulac.Geometry.Hemisphere
public import Dulac.TimeChange

@[expose] public section

/-!
# Lifting limit cycles (Proposition 7.5(v))

The spherical cycles are isolated relative to the sphere. Requiring isolation
also among trajectories at other radii would be inappropriate for a homogeneous
ambient field.
-/

open Set Function

namespace Dulac

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The isolated periodic trajectories in a prescribed phase space. -/
def limitCyclesIn (X : E → E) (M : Set E) : Set (Set E) :=
  {s | IsPeriodicOrbit X s ∧ s ⊆ M ∧ ∃ U : Set E, IsOpen U ∧ s ⊆ U ∧
    ∀ s', IsPeriodicOrbit X s' → s' ⊆ M → s' ⊆ U → s' = s}

theorem IsPeriodicOrbit.image_of_deriv {X : E → E} {Y : F → F} {s : Set E} {f : E → F}
    (hs : IsPeriodicOrbit X s) (hf : InjOn f s)
    (h : ∀ (γ : ℝ → E) (t : ℝ), γ t ∈ s → HasDerivAt γ (X (γ t)) t →
      HasDerivAt (f ∘ γ) (Y (f (γ t))) t) : IsPeriodicOrbit Y (f '' s) := by
  obtain ⟨γ, hγ, ⟨T, hT, hp⟩, ⟨a, b, hab⟩, rfl⟩ := hs
  refine ⟨f ∘ γ, fun t => h γ t (mem_range_self t) (hγ t),
    ⟨T, hT, fun t => congrArg f (hp t)⟩, ?_, range_comp f γ⟩
  exact ⟨a, b, fun he => hab (hf (mem_range_self a) (mem_range_self b) he)⟩

namespace Geometry

noncomputable section

variable {P Q : Poly}

def Form.chartVelocity (w : Form P Q) (p : Plane) :=
  rate w.degree (height p) • field P Q p

theorem Form.orbit_embed (w : Form P Q) {s : Set Plane} (hs : IsPeriodicOrbit (field P Q) s) :
    IsPeriodicOrbit w.velocity (embed '' s) := by
  have h : IsPeriodicOrbit w.chartVelocity s :=
    hs.smul (rate_height_continuous w.degree).continuousOn
      (fun p _ => (rate_height_pos w.degree p).ne') (fun _ _ => rfl)
  exact h.image_of_deriv embed_injective.injOn (fun _ _ _ hγ => w.deriv_embed hγ)

theorem Form.orbit_proj (w : Form P Q) {s : Set Space} (hs : IsPeriodicOrbit w.velocity s)
    (hu : s ⊆ upper) : IsPeriodicOrbit (field P Q) (proj '' s) := by
  have h : IsPeriodicOrbit w.chartVelocity (proj '' s) := by
    refine hs.image_of_deriv (proj_injOn.mono hu) ?_
    intro γ t ht hγ
    have hv := hu ht
    unfold chartVelocity
    rw [height_proj hv]
    exact w.deriv_project hγ hv.1 hv.2.ne'
  exact h.of_smul (rate_height_continuous w.degree).continuousOn
    (fun p _ => (rate_height_pos w.degree p).ne') (fun _ _ => rfl)

theorem embed_image_proj {s : Set Space} (hs : s ⊆ upper) : embed '' (proj '' s) = s := by
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    rwa [embed_proj (hs hv)]
  · intro v hv
    exact ⟨_, ⟨v, hv, rfl⟩, embed_proj (hs hv)⟩

def Form.upperCycles (w : Form P Q) : Set (Set Space) :=
  {s ∈ limitCyclesIn w.velocity sphere | s ⊆ upper}

theorem Form.cycle_embed (w : Form P Q) {s : Set Plane} (hs : IsLimitCycle (field P Q) s) :
    embed '' s ∈ w.upperCycles := by
  obtain ⟨hs, U, hU, hsU, hi⟩ := hs
  let H := {v : Space | 0 < v.2.2}
  have ho : IsOpen H := isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
  have hc : ContinuousOn proj H := fun v hv =>
    (analytic_proj (show 0 < v.2.2 from hv).ne').continuousAt.continuousWithinAt
  have hu : embed '' s ⊆ upper := by rintro _ ⟨p, _, rfl⟩; exact embed_upper p
  refine ⟨⟨w.orbit_embed hs, fun _ hv => (hu hv).1, H ∩ proj ⁻¹' U,
    hc.isOpen_inter_preimage ho hU, ?_, ?_⟩, hu⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨(embed_upper p).2, by simpa using hsU hp⟩
  · intro K hK hKs hKu
    have hup : K ⊆ upper := fun _ hv => ⟨hKs hv, (hKu hv).1⟩
    have he := hi _ (w.orbit_proj hK hup) (image_subset_iff.mpr fun _ hv => (hKu hv).2)
    rw [← embed_image_proj hup, he]

theorem Form.finite_of_upper (w : Form P Q) (h : w.upperCycles.Finite) :
    (limitCycles (field P Q)).Finite := by
  refine (h.image (fun s => proj '' s)).subset ?_
  intro s hs
  exact ⟨embed '' s, w.cycle_embed hs, by simp [← image_comp]⟩

/-- Reduction of Theorem 1.1 to the sphere fields with finite projective singular set. -/
theorem dulacFiniteness_of_upper
    (h : ∀ (P Q : Poly), IsRelPrime P Q → ∀ w : Form P Q, w.upperCycles.Finite) :
    DulacFiniteness := by
  apply dulacFiniteness_of_relPrime
  intro P Q hpq
  by_cases hn : P ≠ 0 ∨ Q ≠ 0
  · obtain ⟨w⟩ := form_exists hn
    exact w.finite_of_upper (h P Q hpq w)
  · push Not at hn
    obtain ⟨rfl, rfl⟩ := hn
    have hz : field 0 0 = fun _ => 0 := by funext p; simp [field, eval, Prod.ext_iff]
    rw [hz, limitCycles_zero]
    exact finite_empty

end
end Geometry
end Dulac
