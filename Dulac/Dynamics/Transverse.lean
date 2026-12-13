module

public import Dulac.Dynamics.Invariant

@[expose] public section

/-!
# Persistence of transverse crossings (Lemma 8.2(ii)–(iii))

A transverse section is described locally by a height function with
nonzero derivative along the vector field. This version also works
inside a surface in an ambient space, by restricting solutions to a
compact set in that surface.
-/

namespace Dulac

open Set Filter TopologicalSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : E → E} {C S : Set E} {γ : ℝ → E}

/-- Locally in the phase space `C`, the section contains the zero set
of a continuous function with nonzero directional derivative along `X`. -/
def ContainsTransversalAt (X : E → E) (C S : Set E) (x : E) : Prop :=
  ∃ (U : Set E) (f : E → ℝ) (D : E →L[ℝ] ℝ),
    IsOpen U ∧ x ∈ U ∧ ContinuousOn f U ∧ f x = 0 ∧ HasFDerivAt f D x ∧ D (X x) ≠ 0 ∧
      ∀ y ∈ U, y ∈ C → f y = 0 → y ∈ S

/-- Both signs occur in every neighbourhood of a simple root. -/
private theorem signs {g : ℝ → ℝ} {a d : ℝ} (h : HasDerivAt g d a)
    (hd : d ≠ 0) (hz : g a = 0) {T : Set ℝ} (hT : T ∈ 𝓝 a) :
    (∃ t ∈ T, g t < 0) ∧ (∃ t ∈ T, 0 < g t) := by
  constructor
  · by_contra! hn
    have hmin : IsLocalMin g a := eventually_of_mem hT fun t ht => hz.le.trans (hn t ht)
    exact hd (hmin.hasDerivAt_eq_zero h)
  · by_contra! hn
    have hmax : IsLocalMax g a := eventually_of_mem hT fun t ht => (hn t ht).trans hz.ge
    exact hd (hmax.hasDerivAt_eq_zero h)

/-- A transversal crossed at time zero by the limit solution is crossed
at arbitrarily nearby times and positions by all sufficiently close
solutions confined to `C`. -/
theorem ContainsTransversalAt.eventually_hits (hs : ContainsTransversalAt X C S (γ 0))
    (hC : IsCompact C) (hX : LocallyLipschitz X) (hγ : ∀ t, HasDerivAt γ (X (γ t)) t)
    {V : Set E} (hV : V ∈ 𝓝 (γ 0)) {T : Set ℝ} (hT : T ∈ 𝓝 0) :
    ∀ᶠ y in 𝓝 (γ 0), ∀ η : ℝ → E, η 0 = y → (∀ t, HasDerivAt η (X (η t)) t) →
      (∀ t, η t ∈ C) → ∃ t ∈ T, η t ∈ V ∩ S := by
  obtain ⟨U, f, D, ho, hu, hf, hz, hd, hn, hsect⟩ := hs
  let I := {η : ℝ → E // (∀ t, HasDerivAt η (X (η t)) t) ∧ ∀ t, η t ∈ C}
  let l : Filter I := comap (fun i => i.val 0) (𝓝 (γ 0))
  have h₀ : Tendsto (fun i : I => i.val 0) l (𝓝 (γ 0)) := tendsto_comap
  have h₁ (i : I) := i.property.1
  have h₂ (i : I) := i.property.2
  obtain ⟨B, hB⟩ := uniform_speed_bound hC hX.continuous.continuousOn h₁ h₂
  have hnbr := tendsto_time_of_lipschitz hB h₀
  obtain ⟨A, hA, N, hN, hsub⟩ :=
    Filter.mem_prod_iff.mp (hnbr (inter_mem (ho.mem_nhds hu) hV))
  have hu' := (hγ 0).continuousAt (ho.mem_nhds hu)
  obtain ⟨a, b, hab, hI⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hN (inter_mem hT hu'))
  have hW : Ioo a b ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds hab
  obtain ⟨⟨p, hp, hneg⟩, ⟨q, hq, hpos⟩⟩ := signs (hd.comp_hasDerivAt 0 (hγ 0)) hn hz hW
  have hconv (t : ℝ) (ht : t ∈ Ioo a b) :
      Tendsto (fun i : I => f (i.val t)) l (𝓝 (f (γ t))) := by
    have hc := hf.continuousAt (ho.mem_nhds (hI ht).2.2)
    exact hc.tendsto.comp (tendsto_solution hC hX h₁ h₂ hγ h₀ t)
  have he : ∀ᶠ i in l, ∃ t ∈ T, i.val t ∈ V ∩ S := by
    filter_upwards [hA, (hconv p hp).eventually_lt_const hneg,
      (hconv q hq).eventually_const_lt hpos] with i hi hip hiq
    have hUV (t : ℝ) (ht : t ∈ Ioo a b) : i.val t ∈ U ∩ V :=
      hsub (show (i, t) ∈ A ×ˢ N from ⟨hi, (hI ht).1⟩)
    have hc : ContinuousOn (f ∘ i.val) (Ioo a b) :=
      hf.comp (hB i).continuous.continuousOn (fun t ht => (hUV t ht).1)
    obtain ⟨t, ht, hroot⟩ :=
      isPreconnected_Ioo.intermediate_value hp hq hc ⟨hip.le, hiq.le⟩
    exact ⟨t, (hI ht).2.1, (hUV t ht).2, hsect _ (hUV t ht).1 (h₂ i t) hroot⟩
  filter_upwards [eventually_comap.mp he] with y hy
  intro η hη hD hm
  exact hy ⟨η, hD, hm⟩ hη

section Limit

variable {ι : Type*} {l : Filter ι} [NeBot l]
  {K : ι → NonemptyCompacts E} {G : NonemptyCompacts E}

/-- Crossings of a Hausdorff limit are approximated by crossings of
the original trajectories. -/
theorem Hausdorff.eventually_meets (ht : Tendsto K l (𝓝 G))
    (hC : IsCompact C) (hX : LocallyLipschitz X)
    (hK : ∀ i, (K i : Set E) ⊆ C) (hI : ∀ i, OrbitInvariant X (K i))
    {x : E} (hx : x ∈ G) (hs : ContainsTransversalAt X C S x)
    {V : Set E} (hV : V ∈ 𝓝 x) :
    ∀ᶠ i in l, ((K i : Set E) ∩ (V ∩ S)).Nonempty := by
  have hg := orbitInvariant ht hC hX.continuous.continuousOn hK hI
  obtain ⟨γ, h₀, hγ, _⟩ := hg x hx
  obtain ⟨z, hz, htz⟩ := (mem_iff ht).mp hx
  subst x
  have he := hs.eventually_hits hC hX hγ hV (T := univ) univ_mem
  filter_upwards [htz.eventually he] with i hi
  obtain ⟨η, hη, hd, hm⟩ := hI i _ (hz i)
  obtain ⟨t, _, hv⟩ := hi η hη hd (fun t => hK i (hm t))
  exact ⟨η t, hm t, hv⟩

/-- Lemma 8.2(ii), with the one-crossing conclusion of part (i) on
the approximating sets. -/
theorem Hausdorff.single_crossing (ht : Tendsto K l (𝓝 G))
    (hC : IsCompact C) (hX : LocallyLipschitz X)
    (hK : ∀ i, (K i : Set E) ⊆ C) (hI : ∀ i, OrbitInvariant X (K i))
    (hS : ∀ x ∈ (G : Set E) ∩ S, ContainsTransversalAt X C S x)
    (hone : ∀ i, ((K i : Set E) ∩ S).Subsingleton) :
    ((G : Set E) ∩ S).Subsingleton := by
  intro x hx y hy
  by_contra hne
  obtain ⟨U, V, hu, hv, hxu, hyv, hd⟩ := t2_separation hne
  have he := eventually_meets ht hC hX hK hI hx.1 (hS x hx) (hu.mem_nhds hxu)
  have he' := eventually_meets ht hC hX hK hI hy.1 (hS y hy) (hv.mem_nhds hyv)
  obtain ⟨i, ⟨x', hx', hU, hs⟩, ⟨y', hy', hV, hs'⟩⟩ := (he.and he').exists
  have heq : x' = y' := hone i ⟨hx', hs⟩ ⟨hy', hs'⟩
  exact disjoint_left.mp hd (heq ▸ hU) hV

end Limit

/-- Local single-plaque assertion of Lemma 8.2(iii). For every open
interval around zero the solution on that interval agrees locally
as a set with the invariant limit. -/
theorem OrbitInvariant.local_image {G : Set E} (hi : OrbitInvariant X G)
    (hC : IsCompact C) (hG : G ⊆ C) (hX : LocallyLipschitz X)
    (hγ : ∀ t, HasDerivAt γ (X (γ t)) t) (h₀ : γ 0 ∈ G ∩ S)
    (hs : ContainsTransversalAt X C S (γ 0)) (hu : (G ∩ S).Subsingleton)
    {T : Set ℝ} (hT : T ∈ 𝓝 0) :
    ∀ᶠ y in 𝓝 (γ 0), y ∈ G ↔ y ∈ γ '' T := by
  have hT' : {t : ℝ | -t ∈ T} ∈ 𝓝 0 :=
    (continuous_neg.continuousAt (x := (0 : ℝ))) (by simpa using hT)
  filter_upwards [hs.eventually_hits hC hX hγ (V := univ) univ_mem hT'] with y hy
  constructor
  · intro hym
    obtain ⟨η, hη, hd, hm⟩ := hi y hym
    obtain ⟨t, ht, _, hts⟩ := hy η hη hd (fun u => hG (hm u))
    have he : η t = γ 0 := hu ⟨hm t, hts⟩ h₀
    have hshift := solution_eq hX (solution_shift hd t) hγ (a := 0) (by simpa using he)
    exact ⟨-t, ht, by simp only [← hshift, neg_add_cancel, hη]⟩
  · rintro ⟨t, _, rfl⟩
    exact hi.mem hX hγ h₀.1 t

end Dulac
