module

public import Dulac.Dynamics.Edges

@[expose] public section

/-!
# The graph trichotomy (Lemma 8.9)

We give a compactness argument for finiteness of the edge set. If there
were infinitely many edges, some sequence of their closures would have
a connected Hausdorff limit. Single plaques exclude all regular points
from that limit. It must then be a single vertex. This is impossible
when the vertex has a neighbourhood containing no whole homoclinic orbit.
-/

namespace Dulac

open Set Filter Function TopologicalSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : E → E} {G s : Set E} {γ : ℝ → E}

/-- A complete regular connecting orbit, allowing coincident endpoints. -/
def IsConnection (X : E → E) (G s : Set E) : Prop :=
  s ⊆ G ∧ ∃ γ : ℝ → E, (∀ t, HasDerivAt γ (X (γ t)) t) ∧ Injective γ ∧ range γ = s ∧
    (∃ x ∈ G, X x = 0 ∧ Tendsto γ atBot (𝓝 x)) ∧ (∃ y ∈ G, X y = 0 ∧ Tendsto γ atTop (𝓝 y))

/-- A vertex has an isolating neighbourhood for homoclinic orbits. -/
def NoSmallLoops (X : E → E) (G : Set E) : Prop :=
  ∀ x ∈ G, X x = 0 → ∃ U ∈ 𝓝 x, ∀ γ : ℝ → E,
    (∀ t, HasDerivAt γ (X (γ t)) t) → Injective γ → (∀ t, γ t ∈ G ∩ U) →
    Tendsto γ atBot (𝓝 x) → Tendsto γ atTop (𝓝 x) → False

/-- As in Lemma 8.9, the graph consists of vertices and disjoint
connecting orbits. There is no restriction on loops or parallel edges. -/
def IsOrbitGraph (X : E → E) (G : Set E) : Prop :=
  IsCompact G ∧ IsConnected G ∧ {x ∈ G | X x = 0}.Finite ∧
    {s | IsConnection X G s}.Nonempty ∧ {s | IsConnection X G s}.Finite ∧
    {s | IsConnection X G s}.Pairwise Disjoint ∧
    {x ∈ G | X x ≠ 0} = ⋃₀ {s | IsConnection X G s}

theorem IsConnection.eq_of_meet (h : IsConnection X G s) {s' : Set E}
    (h' : IsConnection X G s') (hX : LocallyLipschitz X) (hm : (s ∩ s').Nonempty) : s = s' := by
  obtain ⟨_, γ, hγ, _, rfl, _⟩ := h
  obtain ⟨_, η, hη, _, rfl, _⟩ := h'
  exact solution_range_eq_of_meet hX hγ hη hm

theorem IsConnection.connected (h : IsConnection X G s) : IsConnected s := by
  obtain ⟨_, γ, hγ, _, rfl, _⟩ := h
  exact isConnected_range (continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt)

theorem IsConnection.regular (h : IsConnection X G s) (hX : LocallyLipschitz X) :
    s ⊆ {x ∈ G | X x ≠ 0} := by
  obtain ⟨hs, γ, hγ, hinj, rfl, _⟩ := h
  rintro _ ⟨t, rfl⟩
  exact ⟨hs (mem_range_self t), solution_regular hX hγ ⟨0, 1, hinj.ne zero_ne_one⟩ t⟩

/-- If a complete nonconstant solution repeats a point it is periodic. -/
theorem solution_injective_or_periodic (hX : LocallyLipschitz X)
    (hγ : ∀ t, HasDerivAt γ (X (γ t)) t) (hn : ∃ a b, γ a ≠ γ b) :
    Injective γ ∨ IsPeriodicOrbit X (range γ) := by
  by_cases hi : Injective γ
  · exact Or.inl hi
  right
  obtain ⟨a, b, hab, hne⟩ := not_injective_iff.mp hi
  refine ⟨γ, hγ, ?_, hn, rfl⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨b - a, sub_pos.mpr h, (solution_eq_iff_period hX hγ b a).mp hab.symm⟩
  · exact ⟨a - b, sub_pos.mpr h, (solution_eq_iff_period hX hγ a b).mp hab⟩

theorem SinglePlaque.local_range (h : SinglePlaque X G) (hX : LocallyLipschitz X)
    (hγ : ∀ t, HasDerivAt γ (X (γ t)) t) {x : E} (hx : x ∈ range γ)
    (hm : x ∈ G) (hn : X x ≠ 0) : ∀ᶠ y in 𝓝 x, y ∈ G → y ∈ range γ := by
  obtain ⟨η, hη, h₀, he⟩ := h x hm hn
  rw [solution_range_eq_of_meet hX hγ hη ⟨x, hx, 0, h₀⟩]
  exact he.mono fun y hy hym => image_subset_range η _ (hy hym)

/-- A periodic orbit contained in a connected set of single plaques
is relatively open and closed, hence equals that set. -/
theorem SinglePlaque.eq_of_periodic (h : SinglePlaque X G) (hX : LocallyLipschitz X)
    (hG : IsConnected G) (hs : IsPeriodicOrbit X s) (hsub : s ⊆ G) : s = G := by
  have : PreconnectedSpace G := isPreconnected_iff_preconnectedSpace.mp hG.isPreconnected
  have hc := hs.isCompact.isClosed
  obtain ⟨γ, hγ, _, hn, rfl⟩ := hs
  let A : Set G := Subtype.val ⁻¹' range γ
  have ha : IsClopen A := by
    refine ⟨hc.preimage continuous_subtype_val, isOpen_iff_mem_nhds.mpr ?_⟩
    intro x hx
    obtain ⟨t, ht⟩ := hx
    have hr := h.local_range hX hγ ⟨t, ht⟩ x.property (ht ▸ solution_regular hX hγ hn t)
    filter_upwards [(continuous_subtype_val.tendsto x).eventually hr] with y hy
    exact hy y.property
  have hall := ha.eq_univ ⟨⟨γ 0, hsub (mem_range_self 0)⟩, mem_range_self 0⟩
  refine Subset.antisymm hsub fun x hx => ?_
  exact show (⟨x, hx⟩ : G) ∈ A from hall.symm ▸ mem_univ _

/-- When the limit is not periodic, every regular point is on a
connecting orbit. -/
theorem SinglePlaque.connections_cover (h : SinglePlaque X G) (hX : LocallyLipschitz X)
    (hi : OrbitInvariant X G) (hk : IsCompact G) (hc : IsConnected G)
    (hf : {x ∈ G | X x = 0}.Finite) (hn : ¬IsPeriodicOrbit X G) :
    {x ∈ G | X x ≠ 0} = ⋃₀ {s | IsConnection X G s} := by
  apply Subset.antisymm
  · rintro x ⟨hx, hx'⟩
    obtain ⟨γ, h₀, hd, hm⟩ := hi x hx
    have hn' : ∃ a b, γ a ≠ γ b := by
      by_contra! he
      have he' : γ = fun _ => x := funext fun t => (he t 0).trans h₀
      rw [he'] at hd
      exact hx' ((hd 0).unique (hasDerivAt_const 0 x))
    have hsub : range γ ⊆ G := range_subset_iff.mpr hm
    rcases solution_injective_or_periodic hX hd hn' with hinj | hp
    · exact ⟨range γ, ⟨hsub, γ, hd, hinj, rfl, h.endpoints hX hk hf hd hm hinj⟩, 0, h₀⟩
    · exact (hn (h.eq_of_periodic hX hc hp hsub ▸ hp)).elim
  · rintro x ⟨s, hs, hx⟩
    exact IsConnection.regular hs hX hx

/-- An isolating neighbourhood excludes the closure of every whole
connection, since both endpoints would have to be that vertex. -/
theorem NoSmallLoops.excludes (h : NoSmallLoops X G)
    (hf : {x ∈ G | X x = 0}.Finite) {x : E} (hx : x ∈ G) (hz : X x = 0) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∀ s, IsConnection X G s → ¬closure s ⊆ U := by
  obtain ⟨N, hn, he⟩ := h x hx hz
  let F := {x ∈ G | X x = 0} \ {x}
  have hF : IsClosed F := (hf.subset sdiff_subset).isClosed
  refine ⟨interior N \ F, isOpen_interior.sdiff hF, ⟨mem_interior_iff_mem_nhds.mpr hn,
    fun h => h.2 rfl⟩, ?_⟩
  rintro s ⟨hs, γ, hd, hi, rfl, ⟨y, hy, hyz, hbot⟩, ⟨z, hz', hzz, htop⟩⟩ hsub
  have hh (p : E) (hp : p ∈ G) (hpz : X p = 0) (hm : p ∈ closure (range γ)) : p = x := by
    by_contra hne
    exact (hsub hm).2 ⟨⟨hp, hpz⟩, hne⟩
  have hy' := hh y hy hyz (mem_closure_of_tendsto hbot (.of_forall mem_range_self))
  have hz'' := hh z hz' hzz (mem_closure_of_tendsto htop (.of_forall mem_range_self))
  exact he γ hd hi (fun t => ⟨hs (mem_range_self t),
    interior_subset (hsub (subset_closure (mem_range_self t))).1⟩) (hy' ▸ hbot) (hz'' ▸ htop)

/-- A sequence of distinct edges has no regular point in a Hausdorff
limit of its closures. -/
theorem SinglePlaque.limit_connections (h : SinglePlaque X G) (hX : LocallyLipschitz X)
    {s : ℕ → Set E} (hs : ∀ i, IsConnection X G (s i)) (hinj : Injective s)
    {K : ℕ → NonemptyCompacts E} {L : NonemptyCompacts E}
    (hK : ∀ i, (K i : Set E) = closure (s i)) (ht : Tendsto K atTop (𝓝 L))
    {x : E} (hx : x ∈ L) (hxG : x ∈ G) : X x = 0 := by
  by_contra hn
  obtain ⟨γ, hγ, _, hloc⟩ := h x hxG hn
  obtain ⟨U, hsub, ho, hxu⟩ := mem_nhds_iff.mp hloc
  have hm : ∀ᶠ i in atTop, ((K i : Set E) ∩ U).Nonempty :=
    ht ((NonemptyCompacts.isOpen_inter_nonempty_of_isOpen ho).mem_nhds ⟨x, hx, hxu⟩)
  have he : ∀ᶠ i in atTop, s i = range γ := by
    filter_upwards [hm] with i hi
    rw [hK i] at hi
    obtain ⟨z, hz, hzU⟩ := hi
    obtain ⟨y, hyU, hy⟩ := mem_closure_iff.mp hz U ho hzU
    obtain ⟨hiG, η, hη, _, hr, _⟩ := hs i
    have hyy := image_subset_range γ _ (hsub hyU (hiG hy))
    exact hr.symm.trans (solution_range_eq_of_meet hX hη hγ ⟨y, hr.symm ▸ hy, hyy⟩)
  obtain ⟨n, hge⟩ := eventually_atTop.mp he
  exact (Nat.lt_succ_self n).ne (hinj ((hge n le_rfl).trans (hge (n + 1) (Nat.le_succ n)).symm))

theorem SinglePlaque.finite_connections (h : SinglePlaque X G) (hX : LocallyLipschitz X)
    (hk : IsCompact G) (hf : {x ∈ G | X x = 0}.Finite) (hn : NoSmallLoops X G) :
    {s | IsConnection X G s}.Finite := by
  by_contra hi
  let S := {s | IsConnection X G s}
  let f := (show S.Infinite from hi).natEmbedding S
  let s := fun n => (f n).val
  have hs (n : ℕ) : IsConnection X G (s n) := (f n).property
  have hinj : Injective s := Subtype.val_injective.comp f.injective
  have hsub (n : ℕ) : closure (s n) ⊆ G := closure_minimal (hs n).1 hk.isClosed
  have hc (n : ℕ) : IsConnected (closure (s n)) := (hs n).connected.closure
  let K (n : ℕ) : NonemptyCompacts E :=
    ⟨⟨closure (s n), hk.of_isClosed_subset isClosed_closure (hsub n)⟩, (hc n).nonempty⟩
  obtain ⟨L, hLG, φ, hφ, ht⟩ := Hausdorff.exists_subseq hk (K := K) hsub
  have hL : IsConnected (L : Set E) := Hausdorff.connected ht (fun i => hc (φ i))
  have hzero : (L : Set E) ⊆ {x ∈ G | X x = 0} := fun x hx =>
    ⟨hLG hx, h.limit_connections hX (fun i => hs (φ i)) (hinj.comp hφ.injective)
      (K := K ∘ φ) (fun _ => rfl) ht hx (hLG hx)⟩
  have hsing := hL.isPreconnected.isDiscrete_iff_subsingleton.mp (hf.subset hzero).isDiscrete
  obtain ⟨x, hx⟩ := hL.nonempty
  obtain ⟨U, ho, hxu, he⟩ := hn.excludes hf (hzero hx).1 (hzero hx).2
  have hLU : (L : Set E) ⊆ U := fun y hy => hsing hx hy ▸ hxu
  have hKU : ∀ᶠ i in atTop, (K (φ i) : Set E) ⊆ U :=
    ht ((NonemptyCompacts.isOpen_subsets_of_isOpen ho).mem_nhds hLU)
  obtain ⟨i, hi⟩ := hKU.exists
  exact he _ (hs (φ i)) hi

/-- The three possible shapes of the limit in Lemma 8.9 once
single plaques and the exclusion of small loops are established. -/
theorem SinglePlaque.trichotomy (h : SinglePlaque X G) (hX : LocallyLipschitz X)
    (hi : OrbitInvariant X G) (hk : IsCompact G) (hc : IsConnected G)
    (hf : {x ∈ G | X x = 0}.Finite) (hn : NoSmallLoops X G) :
    (∃ x, X x = 0 ∧ G = {x}) ∨ IsPeriodicOrbit X G ∨ IsOrbitGraph X G := by
  by_cases hp : IsPeriodicOrbit X G
  · exact Or.inr (Or.inl hp)
  by_cases hz : ∀ x ∈ G, X x = 0
  · have hgf : G.Finite := hf.subset (fun x hx => ⟨hx, hz x hx⟩)
    have hh := hc.isPreconnected.isDiscrete_iff_subsingleton.mp hgf.isDiscrete
    obtain ⟨x, hx⟩ := hc.nonempty
    exact Or.inl ⟨x, hz x hx, hh.eq_singleton_of_mem hx⟩
  push Not at hz
  have hcov := h.connections_cover hX hi hk hc hf hp
  obtain ⟨x, hx, hxz⟩ := hz
  have hh : x ∈ {x ∈ G | X x ≠ 0} := ⟨hx, hxz⟩
  rw [hcov] at hh
  obtain ⟨s, hs, _⟩ := hh
  refine Or.inr (Or.inr ⟨hk, hc, hf, ⟨s, hs⟩, h.finite_connections hX hk hf hn, ?_, hcov⟩)
  intro a ha b hb hne
  exact disjoint_left.mpr fun y hya hyb => hne (IsConnection.eq_of_meet ha hb hX ⟨y, hya, hyb⟩)

end Dulac
