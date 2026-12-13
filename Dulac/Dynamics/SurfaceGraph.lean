module

public import Dulac.Dynamics.SurfaceReturn
public import Dulac.Dynamics.PatchVertex
public import Dulac.Dynamics.CycleLimit

@[expose] public section

/-!
# Shape of the resolved limit (Lemma 8.9)

Compactness and single crossings give a trichotomy. The triangular
criterion excludes nodal points and provides cone charts for the
remaining equilibria. Analytic passage along the boundary excludes
a regular periodic limit. Thus the remaining case is a finite graph
with saddle or saddle-node vertices.
-/

namespace Dulac.Surface

open Set Filter Function TopologicalSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {X : E → E} {D : Set E} {K : ℕ → NonemptyCompacts E} {G : NonemptyCompacts E}

theorem orbitGraph_of_atlas (hX : LocallyLipschitz X) (hC : IsCompact (closure D))
    (ha : Atlas X D) (ht : Tendsto K atTop (𝓝 G)) (hi : Injective K)
    (hK : ∀ i, (K i : Set E) ∈ limitCyclesIn X D)
    (hf : {x ∈ (G : Set E) | X x = 0}.Finite)
    (hB : ∀ x ∈ G, ∃ B : Patch D x, B.Models X ∧ B.SingleCrossing X ∧
      (X x = 0 → Resolution.Inv B.P B.Q 0)) :
    IsOrbitGraph X G := by
  have hper (i : ℕ) := (hK i).1
  have hm (i : ℕ) := (hK i).2.1.trans subset_closure
  have hG := Hausdorff.subset_closed ht isClosed_closure hm
  have hcone (x : E) (hx : x ∈ G) (hz : X x = 0) : HasConeChart X (closure D) x := by
    obtain ⟨B,hb,_,he⟩ := hB x hx
    exact B.cone_at_limit hX hC hb hz (he hz) ht hper hm hx
  have hsec (x : E) (hx : x ∈ G) (hn : X x ≠ 0) : ∃ S, Nonempty (SectionAt X D S x) := by
    obtain ⟨B,hb,hs,_⟩ := hB x hx
    exact B.exists_section (hG hx) hb hs hn
  have h := Hausdorff.periodic_or_graph ht hC hX hper hm hf hcone (by
    intro x hx hn
    obtain ⟨S,⟨A⟩⟩ := hsec x hx hn
    exact ⟨S,A.mem,fun y hy => A.transversal y hy.2 (hG hy.1),
      fun i => A.single _ (hper i) (hK i).2.1⟩)
  refine h.resolve_left fun hp => ?_
  obtain ⟨γ,hd,_,hn,hr⟩ := show IsPeriodicOrbit X G from hp
  have hx : γ 0 ∈ (G : Set E) := hr ▸ mem_range_self 0
  obtain ⟨_,⟨A⟩⟩ := hsec _ hx (solution_regular hX hd hn 0)
  exact not_periodic_at_section ht hi hX hC ha hK hx A hp

end Dulac.Surface
