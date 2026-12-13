module

public import Dulac.Dynamics.VertexExit
public import Dulac.Dynamics.Gate

@[expose] public section

/-!
# Confined passages between gates of a vertex

An incoming gate is placed strictly inside the outer vertex
disc. A first exit of any late physical cycle occurs near an
outgoing gate. A small adjustment in time reaches that gate,
while the passage remains in the prescribed vertex neighbourhood.
-/

namespace Dulac

open Set Filter Function TopologicalSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : E → E} {C S U : Set E} {x : E}

private theorem short_adjustment (hC : IsCompact C) (hX : LocallyLipschitz X)
    (hx : ContainsTransversalAt X C S x) {γ : ℝ → E} (h₀ : γ 0 = x)
    (hd : ∀ t, HasDerivAt γ (X (γ t)) t) (hU : U ∈ 𝓝 x) :
    ∀ᶠ w in 𝓝 x, ∀ η : ℝ → E, η 0 = w → (∀ t, HasDerivAt η (X (η t)) t) →
      (∀ t, η t ∈ C) → ∃ t, η t ∈ S ∧ ∀ u ∈ uIcc 0 t, η u ∈ U := by
  let I := {η : ℝ → E // (∀ t, HasDerivAt η (X (η t)) t) ∧ ∀ t, η t ∈ C}
  let l : Filter I := comap (fun i => i.val 0) (𝓝 x)
  have hi : Tendsto (fun i : I => i.val 0) l (𝓝 x) := tendsto_comap
  obtain ⟨B,hB⟩ := uniform_speed_bound hC hX.continuous.continuousOn
    (fun i : I => i.property.1) (fun i : I => i.property.2)
  obtain ⟨A,hA,T,hT,hsub⟩ := mem_prod_iff.mp (tendsto_time_of_lipschitz hB hi hU)
  obtain ⟨a,b,hab,ht⟩ := mem_nhds_iff_exists_Ioo_subset.mp hT
  have hnear := (h₀.symm ▸ hx).eventually_hits hC hX hd (V := univ) univ_mem (isOpen_Ioo.mem_nhds hab)
  rw [h₀] at hnear
  have he : ∀ᶠ i in l, ∃ t, i.val t ∈ S ∧ ∀ u ∈ uIcc 0 t, i.val u ∈ U := by
    filter_upwards [hA,hi.eventually hnear] with i ha hn
    obtain ⟨t,ht',_,hS⟩ := hn i.val rfl i.property.1 i.property.2
    refine ⟨t,hS,fun u hu => hsub (show (i,u) ∈ A ×ˢ T from ⟨ha,ht ?_⟩)⟩
    exact ⟨(lt_min hab.1 ht'.1).trans_le hu.1,hu.2.trans_lt (max_lt hab.2 ht'.2)⟩
  filter_upwards [eventually_comap.mp he] with w hw η heq hd hm
  exact hw ⟨η,hd,hm⟩ heq

omit [NormedSpace ℝ E] in
private theorem eventually_covers {K : ℕ → NonemptyCompacts E} {G : NonemptyCompacts E}
    (ht : Tendsto K atTop (𝓝 G)) (hS : IsClosed S) (hU : ∀ y ∈ (G : Set E) ∩ S, U ∈ 𝓝 y) :
    ∀ᶠ i in atTop, (K i : Set E) ∩ S ⊆ U := by
  have hg : (G : Set E) ⊆ interior U ∪ Sᶜ := by
    intro y hy
    by_cases hs : y ∈ S
    · exact Or.inl (mem_interior_iff_mem_nhds.mpr (hU y ⟨hy,hs⟩))
    · exact Or.inr hs
  have he : ∀ᶠ i in atTop, (K i : Set E) ⊆ interior U ∪ Sᶜ :=
    ht ((NonemptyCompacts.isOpen_subsets_of_isOpen (isOpen_interior.union hS.isOpen_compl)).mem_nhds hg)
  exact he.mono fun _ h _ hy => interior_subset ((h hy.1).resolve_right (not_not_intro hy.2))

private theorem IsPeriodicOrbit.traverses {s : Set E} (h : IsPeriodicOrbit X s)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ∃ γ : ℝ → E, γ 0 = x ∧ (∀ t, HasDerivAt γ (X (γ t)) t) ∧
      (∀ t, γ t ∈ s) ∧ ∃ t ≥ (0:ℝ), γ t = y := by
  obtain ⟨η,hd,⟨T,hT,hp⟩,_,rfl⟩ := h
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := (hp.image_Icc hT a).symm ▸ hy
  exact ⟨fun t => η (t+a),by simp,solution_shift hd a,fun t => mem_range_self _,b-a,
    sub_nonneg.mpr hb.1,by simp⟩

namespace Vertex.Discs

open Surface

variable {D : Set E} {K : ℕ → NonemptyCompacts E} {G : NonemptyCompacts E}
  {B : ∀ p : Points X G, Chart X (closure D) p.val}
  {A : ∀ s : Edges X G, Route X G s} {r : ℝ}

theorem eventually_passes (h : Discs (closure D) B A r) (p : Points X G)
    (hX : LocallyLipschitz X) (hC : IsCompact (closure D))
    (ht : Tendsto K atTop (𝓝 G)) (hg : IsOrbitGraph X G)
    (hp : ∀ i, IsPeriodicOrbit X (K i)) (hm : ∀ i, (K i : Set E) ⊆ D)
    (ho : IsOpen U) (hU : h.disk p ⊆ U)
    (hi : Gate X D K x) (hx : x ∈ G) (hin : (B p).scale x < r)
    (hout : ∃ y ∈ (G : Set E), y ∉ h.disk p)
    (O : ∀ s, Gate X D K (h.departure s)) :
    ∀ᶠ i in atTop, ∃ s, (A s).source = p ∧ Runs X ((K i : Set E) ∩ U) (hi.point i) ((O s).point i) := by
  have : Finite (Edges X G) := hg.2.2.2.2.1.to_subtype
  have hG := Hausdorff.subset_closed ht isClosed_closure (fun i => (hm i).trans subset_closure)
  have hR := (h.compact_rim p hC).isClosed
  have hxR : x ∉ h.outerRim p := fun he => hin.ne he.2.1
  obtain ⟨V,hV,hVc,hVR⟩ := exists_mem_nhds_isClosed_subset (hR.isOpen_compl.mem_nhds hxR)
  let W := {w : E | ∃ s, (A s).source = p ∧ ∀ η : ℝ → E, η 0 = w →
    (∀ t, HasDerivAt η (X (η t)) t) → (∀ t, η t ∈ closure D) →
    ∃ t, η t ∈ (O s).locus ∧ ∀ u ∈ uIcc 0 t, η u ∈ U \ V}
  have hW (y : E) (hy : y ∈ (G : Set E) ∩ h.outerRim p) : W ∈ 𝓝 y := by
    obtain ⟨s,hs,he⟩ := h.exit_rim hG hg p hy.1 hy.2.2.1 hy.2.2.2
    have hne : U \ V ∈ 𝓝 y := (ho.sdiff hVc).mem_nhds
      ⟨hU ⟨hy.2.1,hy.2.2.1.le⟩,fun hh => hVR hh hy.2⟩
    subst y
    have ha := (O s).chart.transversal _ (O s).chart.mem (hG hy.1)
    have h₀ : (fun t => (A s).curve (t+h.leave s)) 0 = h.departure s := by simp [departure]
    have hh := short_adjustment hC hX ha h₀ (solution_shift (A s).ode (h.leave s)) hne
    exact hh.mono fun _ hw => ⟨s,hs,hw⟩
  have hstart : ∀ᶠ i in atTop, (B p).scale (hi.point i) < r :=
    ((h.scale_cont p ⟨hG hx,hin.le⟩).tendsto.comp hi.converges).eventually_lt_const hin
  have hstop : ∀ᶠ i in atTop, ((K i : Set E) ∩ (h.disk p)ᶜ).Nonempty :=
    ht ((NonemptyCompacts.isOpen_inter_nonempty_of_isOpen (h.compact_disk p hC).isClosed.isOpen_compl).mem_nhds hout)
  filter_upwards [hstart,hstop,hi.visits,hi.converges hV,eventually_covers ht hR hW,
    eventually_all.mpr (fun s => (O s).meets)] with i hstart hstop hvisit hv hw ho'
  obtain ⟨y,hy,hy'⟩ := hstop
  obtain ⟨γ,h₀,hd,hmem,b,hb,hb'⟩ := (hp i).traverses hvisit.1 hy
  change γ 0 = hi.point i at h₀
  have hC' (t : ℝ) := subset_closure (hm i (hmem t))
  have hstop' : r ≤ (B p).scale (γ b) := by
    rw [hb']
    exact le_of_not_gt fun hh => hy' ⟨subset_closure (hm i hy),hh.le⟩
  obtain ⟨t,ht',hR',hinside⟩ := h.first_exit p hC hd hC' (h₀.symm ▸ hstart) hb hstop'
  obtain ⟨s,hs,hadj⟩ := hw ⟨hmem t,hR'⟩
  obtain ⟨d,hd',hnear⟩ := hadj (fun u => γ (u+t)) (by simp) (solution_shift hd t) (fun u => hC' (u+t))
  have hpos : 0 < d+t := by
    by_contra! hn
    have hm' : -t ∈ uIcc 0 d := ⟨(min_le_right _ _).trans (by linarith),
      (neg_nonpos.mpr ht'.le).trans (le_max_left _ _)⟩
    have hnv := (hnear _ hm').2
    simp only [neg_add_cancel,h₀] at hnv
    exact hnv hv
  have heq := (O s).chart.single _ (hp i) (hm i) ⟨hmem (d+t),hd'⟩ (ho' s).1
  refine ⟨s,hs,d+t,γ,hpos,h₀,heq,fun u hu => ⟨hd u,hmem u,?_⟩⟩
  rcases le_total u t with hut | htu
  · exact hU (hinside u ⟨hu.1,hut⟩)
  have hm' : u-t ∈ uIcc 0 d := ⟨(min_le_left _ _).trans (sub_nonneg.mpr htu),
    (sub_le_iff_le_add.mpr hu.2).trans (le_max_right _ _)⟩
  simpa only [sub_add_cancel] using (hnear _ hm').1

end Vertex.Discs
end Dulac
