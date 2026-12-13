module

public import Dulac.Dynamics.Transverse
public import Dulac.Dynamics.Circle
public import Mathlib.Topology.Connected.TotallyDisconnected

@[expose] public section

/-!
# Endpoints of the regular orbits in a cycle limit (Lemma 8.9)

The local input is a single plaque at each regular point. If an
injective complete solution accumulated at a regular point then
arbitrarily late times would lie on a bounded time segment of
the same solution, contradicting injectivity.
-/

namespace Dulac

open Set Filter Function
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : E → E} {G : Set E} {γ η : ℝ → E}

/-- The complete solution through a regular point locally exhausts
the set in bounded time. -/
def SinglePlaque (X : E → E) (G : Set E) : Prop :=
  ∀ x ∈ G, X x ≠ 0 → ∃ γ : ℝ → E, (∀ t, HasDerivAt γ (X (γ t)) t) ∧ γ 0 = x ∧
    ∀ᶠ y in 𝓝 x, y ∈ G → y ∈ γ '' Ioo (-1) 1

theorem OrbitInvariant.singlePlaque (hi : OrbitInvariant X G) {C : Set E}
    (hC : IsCompact C) (hG : G ⊆ C) (hX : LocallyLipschitz X)
    (h : ∀ x ∈ G, X x ≠ 0 → ∃ S : Set E, x ∈ S ∧
      ContainsTransversalAt X C S x ∧ (G ∩ S).Subsingleton) :
    SinglePlaque X G := by
  intro x hx hn
  obtain ⟨S, hs, htr, hu⟩ := h x hx hn
  obtain ⟨γ, h₀, hγ, _⟩ := hi x hx
  subst x
  refine ⟨γ, hγ, rfl, ?_⟩
  exact (hi.local_image hC hG hX hγ ⟨hx, hs⟩ htr hu
    (Ioo_mem_nhds neg_one_lt_zero zero_lt_one)).mono (fun _ hy => hy.mp)

theorem solution_translate_of_meet (hX : LocallyLipschitz X)
    (hγ : ∀ t, HasDerivAt γ (X (γ t)) t) (hη : ∀ t, HasDerivAt η (X (η t)) t)
    (hm : (range γ ∩ range η).Nonempty) :
    ∃ a : ℝ, γ = fun t => η (t + a) := by
  obtain ⟨_, ⟨b, rfl⟩, c, he⟩ := hm
  refine ⟨c - b, solution_eq hX hγ (solution_shift hη _) (a := b) ?_⟩
  rwa [add_comm, sub_add_cancel, eq_comm]

theorem solution_range_eq_of_meet (hX : LocallyLipschitz X)
    (hγ : ∀ t, HasDerivAt γ (X (γ t)) t) (hη : ∀ t, HasDerivAt η (X (η t)) t)
    (hm : (range γ ∩ range η).Nonempty) : range γ = range η := by
  obtain ⟨a, rfl⟩ := solution_translate_of_meet hX hγ hη hm
  have hs : Surjective (fun t : ℝ => t + a) := fun t => ⟨t - a, sub_add_cancel _ _⟩
  exact hs.range_comp η

theorem solution_regular (hX : LocallyLipschitz X)
    (hγ : ∀ t, HasDerivAt γ (X (γ t)) t) (hn : ∃ a b, γ a ≠ γ b) (t : ℝ) :
    X (γ t) ≠ 0 := by
  intro hz
  have hd (u : ℝ) : HasDerivAt (fun _ => γ t) (X (γ t)) u := by
    rw [hz]
    exact hasDerivAt_const _ _
  have he := solution_eq hX hγ hd (a := t) rfl
  obtain ⟨a, b, hab⟩ := hn
  exact hab ((congrFun he a).trans (congrFun he b).symm)

/-- A regular point cannot accumulate along an injective orbit at
either infinite time end. -/
theorem SinglePlaque.zero_of_cluster (h : SinglePlaque X G) (hX : LocallyLipschitz X)
    (hγ : ∀ t, HasDerivAt γ (X (γ t)) t) (hm : ∀ t, γ t ∈ G) (hi : Injective γ)
    {l : Filter ℝ} (hl : ∀ a b : ℝ, ∀ᶠ t in l, t ∉ Ioo a b)
    {x : E} (hx : x ∈ G) (hc : MapClusterPt x l γ) : X x = 0 := by
  by_contra hn
  obtain ⟨η, hη, _, he⟩ := h x hx hn
  have hf : ∃ᶠ t in l, γ t ∈ η '' Ioo (-1) 1 :=
    (hc.frequently he).mono fun t ht => ht (hm t)
  obtain ⟨t, u, _, hut⟩ := hf.exists
  obtain ⟨a, ha⟩ := solution_translate_of_meet hX hη hγ
    ⟨γ t, ⟨u, hut⟩, mem_range_self t⟩
  obtain ⟨s, ⟨v, hv, hvs⟩, hnot⟩ := (hf.and_eventually (hl (-1 + a) (1 + a))).exists
  rw [ha] at hvs
  have htime : v + a = s := hi hvs
  exact hnot (htime ▸ ⟨add_lt_add_left hv.1 a, add_lt_add_left hv.2 a⟩)

omit [NormedSpace ℝ E] in
/-- If a continuous curve in a compact space has only finitely
many possible cluster points at an end, it has a limit there.
The filter is required to have a basis of connected sets. -/
theorem tendsto_of_finite_cluster {l : Filter ℝ} [NeBot l]
    (hl : ∀ s ∈ l, ∃ t ∈ l, IsPreconnected t ∧ t ⊆ s)
    (hG : IsCompact G) (hc : Continuous γ) (hm : ∀ t, γ t ∈ G)
    {F : Set E} (hf : F.Finite) (hfin : ∀ x ∈ G, MapClusterPt x l γ → x ∈ F) :
    ∃ x ∈ F, Tendsto γ l (𝓝 x) := by
  have hm' : ∀ᶠ t in l, γ t ∈ G := .of_forall hm
  obtain ⟨x, hx, hcx⟩ := hG.exists_mapClusterPt_of_frequently hm'.frequently
  refine ⟨x, hfin x hx hcx, hG.tendsto_nhds_of_unique_mapClusterPt hm' ?_⟩
  intro y hy hcy
  by_contra hne
  have hy' : y ∈ F \ {x} := ⟨hfin _ hy hcy, hne⟩
  have hd : Disjoint ({x} : Set E) (F \ {x}) := disjoint_left.mpr fun _ h₁ h₂ => h₂.2 h₁
  obtain ⟨u, v, hu, hv, hxu, hFv, huv⟩ :=
    normal_separation isClosed_singleton (hf.subset sdiff_subset).isClosed hd
  have hu' : u ∈ 𝓝 x := hu.mem_nhds (hxu rfl)
  have hv' : v ∈ 𝓝 y := hv.mem_nhds (hFv hy')
  have hUV : u ∪ v ∈ 𝓝ˢ F := by
    apply mem_nhdsSet_iff_forall.mpr
    intro z hz
    apply (hu.union hv).mem_nhds
    rcases eq_or_ne z x with he | he
    · exact Or.inl (hxu he)
    · exact Or.inr (hFv ⟨hz, he⟩)
  obtain ⟨s, hs, hpre, hsub⟩ := hl _ (hG.tendsto_nhdsSet_of_mapClusterPt hm' hfin hUV)
  obtain ⟨a, hau, has⟩ := ((hcx.frequently hu').and_eventually hs).exists
  obtain ⟨b, hbv, hbs⟩ := ((hcy.frequently hv').and_eventually hs).exists
  obtain ⟨t, _, htu, htv⟩ := hpre _ _ (hu.preimage hc) (hv.preimage hc)
    hsub ⟨a, has, hau⟩ ⟨b, hbs, hbv⟩
  exact disjoint_left.mp huv htu htv

/-- Both ends of an injective regular trajectory converge to
singular points. They may be the same point. -/
theorem SinglePlaque.endpoints (h : SinglePlaque X G) (hX : LocallyLipschitz X)
    (hG : IsCompact G) (hf : {x ∈ G | X x = 0}.Finite)
    (hγ : ∀ t, HasDerivAt γ (X (γ t)) t) (hm : ∀ t, γ t ∈ G) (hi : Injective γ) :
    (∃ x ∈ G, X x = 0 ∧ Tendsto γ atBot (𝓝 x)) ∧
      (∃ y ∈ G, X y = 0 ∧ Tendsto γ atTop (𝓝 y)) := by
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  have he (l : Filter ℝ) [NeBot l]
      (h₁ : ∀ s ∈ l, ∃ t ∈ l, IsPreconnected t ∧ t ⊆ s)
      (h₂ : ∀ a b : ℝ, ∀ᶠ t in l, t ∉ Ioo a b) :
      ∃ x ∈ G, X x = 0 ∧ Tendsto γ l (𝓝 x) := by
    obtain ⟨x, ⟨hx, hz⟩, ht⟩ := tendsto_of_finite_cluster h₁ hG hc hm hf
      (fun x hx hcl => ⟨hx, h.zero_of_cluster hX hγ hm hi h₂ hx hcl⟩)
    exact ⟨x, hx, hz, ht⟩
  constructor
  · refine he atBot ?_ (fun a _ => (eventually_le_atBot a).mono fun t ht hh => ht.not_gt hh.1)
    intro s hs
    obtain ⟨a, ha⟩ := eventually_atBot.mp hs
    exact ⟨Iic a, eventually_le_atBot _, isPreconnected_Iic, ha⟩
  · refine he atTop ?_ (fun _ b => (eventually_ge_atTop b).mono fun t ht hh => ht.not_gt hh.2)
    intro s hs
    obtain ⟨a, ha⟩ := eventually_atTop.mp hs
    exact ⟨Ici a, eventually_ge_atTop _, isPreconnected_Ici, ha⟩

end Dulac
