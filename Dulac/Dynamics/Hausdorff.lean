module

public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Sequences

@[expose] public section

/-!
# Hausdorff limits of continua (Lemma 7.6)

The metric on `NonemptyCompacts M` is the Hausdorff metric
(`NonemptyCompacts.dist_eq`). The ambient space need not be compact if
the sets in the sequence are contained in a common compact subset.
-/

namespace Dulac.Hausdorff

open Set Filter TopologicalSpace
open scoped Topology

variable {M : Type*} [MetricSpace M] {C : Set M}

/-- Blaschke selection inside a compact subset of a metric space. -/
theorem exists_subseq (hC : IsCompact C) {K : ℕ → NonemptyCompacts M}
    (hK : ∀ i, (K i : Set M) ⊆ C) :
    ∃ G : NonemptyCompacts M, (G : Set M) ⊆ C ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (K ∘ φ) atTop (𝓝 G) :=
  (NonemptyCompacts.isCompact_subsets_of_isCompact hC).tendsto_subseq hK

section Limit

variable {ι : Type*} {l : Filter ι} [NeBot l]
  {K : ι → NonemptyCompacts M} {G : NonemptyCompacts M} {x : M}

/-- Closed constraints on each set survive passage to the limit. -/
theorem subset_closed (h : Tendsto K l (𝓝 G)) (hc : IsClosed C)
    (hk : ∀ i, (K i : Set M) ⊆ C) : (G : Set M) ⊆ C :=
  (NonemptyCompacts.isClosed_subsets_of_isClosed hc).mem_of_tendsto h (.of_forall hk)

/-- This applies to any subsequence or finer nontrivial filter as well. -/
theorem mem_of_tendsto (h : Tendsto K l (𝓝 G)) {z : ι → M}
    (hz : ∀ i, z i ∈ K i) (ht : Tendsto z l (𝓝 x)) : x ∈ G := by
  have hd := (NonemptyCompacts.uniformContinuous_infDist.continuous.tendsto (x, G)).comp
    (ht.prodMk_nhds h)
  change Tendsto (fun i => Metric.infDist (z i) (K i)) l (𝓝 (Metric.infDist x G)) at hd
  have hz' (i : ι) : Metric.infDist (z i) (K i) = 0 := Metric.infDist_zero_of_mem (hz i)
  simp only [hz'] at hd
  exact (G.isCompact.isClosed.mem_iff_infDist_zero G.nonempty).mpr
    (tendsto_nhds_unique hd tendsto_const_nhds)

/-- Every point of the limit can be approximated along the full sequence. -/
theorem mem_iff (h : Tendsto K l (𝓝 G)) :
    x ∈ G ↔ ∃ z : ι → M, (∀ i, z i ∈ K i) ∧ Tendsto z l (𝓝 x) := by
  constructor
  · intro hx
    choose z hz hd using fun i => (K i).isCompact.exists_infDist_eq_dist (K i).nonempty x
    refine ⟨z, hz, ?_⟩
    have hi : Tendsto (fun i => Metric.infDist x (K i)) l (𝓝 (Metric.infDist x G)) :=
      (NonemptyCompacts.lipschitz_infDist_const x).continuous.continuousAt.tendsto.comp h
    rw [Metric.infDist_zero_of_mem hx] at hi
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [hd, dist_comm x] using hi
  · rintro ⟨z, hz, ht⟩
    exact mem_of_tendsto h hz ht

theorem connected (h : Tendsto K l (𝓝 G))
    (hc : ∀ i, IsConnected (K i : Set M)) : IsConnected (G : Set M) := by
  refine ⟨G.nonempty, (isPreconnected_iff_subset_of_fully_disjoint_closed
    G.isCompact.isClosed).mpr ?_⟩
  intro a b ha hb hab hd
  obtain ⟨u, v, hu, hv, hau, hbv, huv⟩ := normal_separation ha hb hd
  by_contra! hn
  obtain ⟨x, hx, hxb⟩ := not_subset.mp hn.2
  obtain ⟨y, hy, hya⟩ := not_subset.mp hn.1
  have hgu : ((G : Set M) ∩ u).Nonempty := ⟨x, hx, hau ((hab hx).resolve_right hxb)⟩
  have hgv : ((G : Set M) ∩ v).Nonempty := ⟨y, hy, hbv ((hab hy).resolve_left hya)⟩
  have hg : (G : Set M) ⊆ u ∪ v := hab.trans (union_subset_union hau hbv)
  have he : ∀ᶠ i in l, (K i : Set M) ⊆ u ∪ v :=
    h ((NonemptyCompacts.isOpen_subsets_of_isOpen (hu.union hv)).mem_nhds hg)
  have heu : ∀ᶠ i in l, ((K i : Set M) ∩ u).Nonempty :=
    h ((NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hu).mem_nhds hgu)
  have hev : ∀ᶠ i in l, ((K i : Set M) ∩ v).Nonempty :=
    h ((NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hv).mem_nhds hgv)
  obtain ⟨i, hi, hiu, hiv⟩ := (he.and (heu.and hev)).exists
  obtain ⟨z, _, hzu, hzv⟩ := (hc i).isPreconnected u v hu hv hi hiu hiv
  exact disjoint_left.mp huv hzu hzv

/-- Invariance passes to the limit. This applies separately to each time map
of a continuous flow, including negative times. -/
theorem mapsTo (h : Tendsto K l (𝓝 G)) {f : M → M} (hf : Continuous f)
    (hm : ∀ i, MapsTo f (K i) (K i)) : MapsTo f G G := by
  intro x hx
  obtain ⟨z, hz, ht⟩ := (mem_iff h).mp hx
  exact mem_of_tendsto h (fun i => hm i (hz i)) (hf.continuousAt.tendsto.comp ht)

end Limit

/-- Infinitely many distinct continua in a compact set yield a convergent
sequence of distinct continua and a connected nonempty limit. -/
theorem extract {S : Set (Set M)} (hS : S.Infinite) (hC : IsCompact C)
    (hk : ∀ s ∈ S, IsCompact s) (hc : ∀ s ∈ S, IsConnected s) (hs : ∀ s ∈ S, s ⊆ C) :
    ∃ (K : ℕ → NonemptyCompacts M) (G : NonemptyCompacts M),
      Function.Injective K ∧ (∀ i, (K i : Set M) ∈ S) ∧
      Tendsto K atTop (𝓝 G) ∧ (G : Set M) ⊆ C ∧ IsConnected (G : Set M) := by
  let f := hS.natEmbedding S
  let A (n : ℕ) : NonemptyCompacts M :=
    ⟨⟨(f n).val, hk _ (f n).property⟩, (hc _ (f n).property).nonempty⟩
  have hinj : Function.Injective A := by
    intro i j hij
    apply f.injective
    exact Subtype.ext (congrArg (fun s : NonemptyCompacts M => (s : Set M)) hij)
  have hA (i : ℕ) : (A i : Set M) ∈ S := (f i).property
  obtain ⟨G, hG, φ, hφ, ht⟩ := exists_subseq (K := A) hC (fun i => hs _ (hA i))
  exact ⟨A ∘ φ, G, hinj.comp hφ.injective, fun i => hA (φ i), ht, hG,
    connected ht (fun i => hc _ (hA (φ i)))⟩

end Dulac.Hausdorff
