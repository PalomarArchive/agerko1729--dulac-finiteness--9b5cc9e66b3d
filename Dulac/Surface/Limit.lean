module

public import Dulac.Surface.Spherical
public import Dulac.Dynamics.SurfaceGraph

@[expose] public section

/-!
# From polynomial fields to a graph of elementary singularities (§§7–8.3)

The graph is obtained after resolution. Compactness and the crossing
property suffice here. There is no need to first pass to nested curves.
-/

namespace Dulac.Surface

open Set Filter TopologicalSpace Function
open scoped Topology

/-- Distinct isolated cycles tending to a finite graph on a resolved
compact physical surface. -/
structure GraphLimit (V : Phase) where
  resolved : V.Bounded 0
  K : ℕ → NonemptyCompacts V.E
  G : NonemptyCompacts V.E
  inj : Injective K
  cycle : ∀ i, (K i : Set V.E) ∈ limitCyclesIn V.X V.D
  tendsto : Tendsto K atTop (𝓝 G)
  domain : (G : Set V.E) ⊆ closure V.D
  graph : IsOrbitGraph V.X G

theorem Phase.Bounded.graphLimit {V : Phase} (h : V.Bounded 0) (hi : (limitCyclesIn V.X V.D).Infinite) :
    Nonempty (GraphLimit V) := by
  obtain ⟨K,G,hinj,hK,ht,hd,_⟩ := Hausdorff.extract hi V.compact
    (fun _ hc => hc.1.isCompact) (fun _ hc => hc.1.isConnected)
    (fun _ hc => hc.2.1.trans subset_closure)
  have hf : {x ∈ (G : Set V.E) | V.X x = 0}.Finite :=
    h.finite.subset fun _ hx => ⟨hd hx.1,hx.2⟩
  have hg := orbitGraph_of_atlas V.smooth.locallyLipschitz V.compact h.atlas ht hinj hK hf
    (fun x hx => h.terminal x (hd hx))
  exact ⟨⟨h,K,G,hinj,hK,ht,hd,hg⟩⟩

theorem GraphLimit.saddle {V : Phase} (g : GraphLimit V)
    {x : V.E} (hx : x ∈ g.G) (hz : V.X x = 0) :
    ∃ B : Patch V.D x, B.Models V.X ∧ B.SingleCrossing V.X ∧
      ∃ A : Vertex.Chart V.X (closure V.D) x, ∃ L : Plane ≃L[ℝ] Plane,
        A.SaddleDiagonal ∧ A.coord = L ∘ B.coord ∧ A.field = L ∘ B.model ∘ L.symm := by
  obtain ⟨B,hB,hs,he⟩ := g.resolved.terminal x (g.domain hx)
  exact ⟨B,hB,hs,B.saddle_at_limit V.smooth.locallyLipschitz V.compact hB hz (he hz)
    g.tendsto (fun i => (g.cycle i).1) (fun i => (g.cycle i).2.1.trans subset_closure) hx⟩

theorem infinite_implies_graph {P Q : Poly} (hr : IsRelPrime P Q) (w : Geometry.Form P Q)
    (h : w.upperCycles.Infinite) :
    ∃ W, Phase.Chain w.phase W ∧ Nonempty (GraphLimit W) := by
  obtain ⟨W,hW,hw⟩ := w.global_resolution hr
  exact ⟨W,hW,hw.graphLimit (hW.infinite (w.infinite_phase h))⟩

/-- A reduction to the remaining return-map argument at the resolved graph. -/
theorem dulacFiniteness_of_no_graph (h : ∀ V, GraphLimit V → False) : DulacFiniteness := by
  apply Geometry.dulacFiniteness_of_upper
  intro P Q hr w
  by_contra hn
  obtain ⟨V,_,⟨g⟩⟩ := infinite_implies_graph hr w hn
  exact h V g

end Dulac.Surface
