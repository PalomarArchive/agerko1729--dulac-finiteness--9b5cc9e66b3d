module

public import Dulac.Dynamics.Node
public import Dulac.Dynamics.Elementary
public import Dulac.Surface.Patch

@[expose] public section

/-!
# Elementary patches at a cycle limit
-/

namespace Dulac.Surface.Patch

open Set Filter TopologicalSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {X : E → E} {D : Set E} {x : E} (B : Patch D x)

theorem exists_vertexChart (hx : x ∈ closure D) (hm : B.Models X) :
    ∃ A : Vertex.Chart X (closure D) x, A.coord = B.coord ∧ A.field = B.model := by
  obtain ⟨U, hU, ho, hu⟩ := exists_mem_nhds_isClosed_subset
    (B.lc.and (B.ac.eventually_analyticAt.and (B.push hm)))
  have hreg : ContDiffAt ℝ 1 B.model (B.coord x) := by
    rw [B.c0]
    exact B.analytic_model.contDiffAt
  have hi : InjOn B.coord (closure D ∩ U) := by
    intro y hy z hz h
    exact ((hu hy.2).1 hy.1).symm.trans ((congrArg B.lift h).trans ((hu hz.2).1 hz.1))
  have hd : ∀ y ∈ closure D ∩ U, ∃ L : E →L[ℝ] Plane,
      HasFDerivAt B.coord L y ∧ L (X y) = B.model (B.coord y) := fun y hy =>
    ⟨_, (hu hy.2).2.1.differentiableAt.hasFDerivAt, (hu hy.2).2.2 hy.1⟩
  exact ⟨⟨hx,U,hU,ho,B.coord,B.model,hreg,hi,hd⟩,rfl,rfl⟩

/-- At a limit of periodic trajectories, the elementary chart in the
resolution tree can be linearly transformed into saddle or saddle-node
coordinates. -/
theorem saddle_at_limit (hX : LocallyLipschitz X) (hC : IsCompact (closure D))
    (hm : B.Models X) (hz : X x = 0) (he : Resolution.Inv B.P B.Q 0)
    {K : ℕ → NonemptyCompacts E} {G : NonemptyCompacts E} (ht : Tendsto K atTop (𝓝 G))
    (hp : ∀ i, IsPeriodicOrbit X (K i)) (hK : ∀ i, (K i : Set E) ⊆ closure D) (hx : x ∈ G) :
    ∃ A : Vertex.Chart X (closure D) x, ∃ L : Plane ≃L[ℝ] Plane,
      A.SaddleDiagonal ∧ A.coord = L ∘ B.coord ∧ A.field = L ∘ B.model ∘ L.symm := by
  obtain ⟨A, ha, hf⟩ := B.exists_vertexChart (Hausdorff.subset_closed ht isClosed_closure hK hx) hm
  have htri := he.triangular A (by rw [ha, B.c0]) hz B.ar.differentiableAt B.nz
    (Eventually.of_forall fun v => congrFun hf v)
  obtain ⟨L, hL⟩ := A.saddle_at_limit hX hC hz ht hp hK hx htri
  exact ⟨A.rechart L, L, hL, by simp [Vertex.Chart.rechart,ha], by simp [Vertex.Chart.rechart,hf]⟩

theorem cone_at_limit (hX : LocallyLipschitz X) (hC : IsCompact (closure D))
    (hm : B.Models X) (hz : X x = 0) (he : Resolution.Inv B.P B.Q 0)
    {K : ℕ → NonemptyCompacts E} {G : NonemptyCompacts E} (ht : Tendsto K atTop (𝓝 G))
    (hp : ∀ i, IsPeriodicOrbit X (K i)) (hK : ∀ i, (K i : Set E) ⊆ closure D) (hx : x ∈ G) :
    HasConeChart X (closure D) x := by
  obtain ⟨A, _, hA, _⟩ := B.saddle_at_limit hX hC hm hz he ht hp hK hx
  exact A.cone hA.diagonal

end Dulac.Surface.Patch
