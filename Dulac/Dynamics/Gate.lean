module

public import Dulac.Dynamics.SurfaceReturn
public import Dulac.Dynamics.Graph

@[expose] public section

/-!
# Traces of the periodic orbits on an analytic gate

One crossing and persistence of transverse intersections make
their section coordinates converge to the origin. An orbit graph
is disjoint from every periodic orbit of the field.
-/

namespace Dulac

open Set Function Filter TopologicalSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : E → E} {D S s : Set E} {x : E}

theorem IsOrbitGraph.disjoint_periodic {G : Set E} (h : IsOrbitGraph X G)
    (hX : LocallyLipschitz X) (hp : IsPeriodicOrbit X s) : Disjoint G s := by
  obtain ⟨γ,hd,⟨T,hT,hper⟩,hn,rfl⟩ := hp
  apply disjoint_left.mpr
  rintro _ hx ⟨t,rfl⟩
  have hreg : γ t ∈ {x ∈ G | X x ≠ 0} := ⟨hx,solution_regular hX hd hn t⟩
  rw [h.2.2.2.2.2.2] at hreg
  obtain ⟨_,⟨_,η,hd',hi,rfl,_⟩,u,he⟩ := hreg
  have hshift := solution_eq hX (solution_shift hd' u) (solution_shift hd t)
    (a := 0) (by simpa using he)
  have heq : η (T+u) = η u := by
    rw [show η (T+u) = γ (T+t) from congrFun hshift T, add_comm T, hper t, he]
  linarith [hi heq]

namespace Surface

variable {K : ℕ → NonemptyCompacts E} {G : NonemptyCompacts E}

/-- The section and the scalar sequence of its crossings. -/
structure Gate (X : E → E) (D : Set E) (K : ℕ → NonemptyCompacts E) (x : E) where
  locus : Set E
  chart : SectionAt X D locus x
  seq : ℕ → ℝ
  tends : Tendsto seq atTop (𝓝 0)
  visits : ∀ᶠ i in atTop, chart.arc (seq i) ∈ K i ∧ seq i ≠ 0

noncomputable def Gate.point (A : Gate X D K x) (i : ℕ) := A.chart.arc (A.seq i)

theorem Gate.converges (A : Gate X D K x) : Tendsto A.point atTop (𝓝 x) := by
  change Tendsto (A.chart.arc ∘ A.seq) _ _
  simpa only [A.chart.base] using A.chart.arc_an.continuousAt.tendsto.comp A.tends

theorem Gate.meets (A : Gate X D K x) :
    ∀ᶠ i in atTop, A.point i ∈ (K i : Set E) ∩ A.locus ∧ A.chart.coord (A.point i) = A.seq i := by
  filter_upwards [A.visits,A.tends.eventually A.chart.maps] with i hi hm
  exact ⟨⟨hi.1,hm.1⟩,hm.2.1⟩

theorem Gate.injective (A : Gate X D K x) (hX : LocallyLipschitz X)
    (hi : Injective K) (hp : ∀ i, IsPeriodicOrbit X (K i)) :
    ∃ n, InjOn A.seq (Ici n) := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp A.visits
  refine ⟨n,fun i hni j hnj he => hi (NonemptyCompacts.ext ?_)⟩
  apply (hp i).eq_of_meet (hp j) hX
  exact ⟨_,(hn i hni).1,he.symm ▸ (hn j hnj).1⟩

theorem SectionAt.gate (A : SectionAt X D S x)
    (hX : LocallyLipschitz X) (hC : IsCompact (closure D))
    (hp : ∀ i, IsPeriodicOrbit X (K i)) (hm : ∀ i, (K i : Set E) ⊆ D)
    (ht : Tendsto K atTop (𝓝 G)) (hg : IsOrbitGraph X G) (hx : x ∈ G) :
    ∃ B : Gate X D K x, B.locus = S ∧ B.chart.arc = A.arc ∧ B.chart.coord = A.coord := by
  classical
  have hm' (i : ℕ) := (hm i).trans subset_closure
  have hx' := Hausdorff.subset_closed ht isClosed_closure hm' hx
  have he {U : Set E} (hU : U ∈ 𝓝 x) :=
    Hausdorff.eventually_meets ht hC hX hm' (fun i => (hp i).orbitInvariant)
      hx (A.transversal _ A.mem hx') hU
  let y (i : ℕ) := if h : ((K i : Set E) ∩ S).Nonempty then h.choose else x
  have hy (i) (h : ((K i : Set E) ∩ S).Nonempty) : y i ∈ (K i : Set E) ∩ S := by
    simpa [y,h] using h.choose_spec
  have hy' : ∀ᶠ i in atTop, y i ∈ (K i : Set E) ∩ S := by
    filter_upwards [he univ_mem] with i hi
    exact hy i (by simpa using hi)
  have ht' : Tendsto y atTop (𝓝 x) := by
    intro U hU
    change ∀ᶠ i in atTop, y i ∈ U
    filter_upwards [he hU,hy'] with i hi hi'
    obtain ⟨z,hz,hzU,hzS⟩ := hi
    rwa [A.single _ (hp i) (hm i) hi' ⟨hz,hzS⟩]
  let a := A.coord ∘ y
  have ha : Tendsto a atTop (𝓝 0) := A.coord_base ▸ A.coord_an.continuousAt.tendsto.comp ht'
  have hv : ∀ᶠ i in atTop, A.arc (a i) ∈ K i ∧ a i ≠ 0 := by
    filter_upwards [hy'] with i hi
    have heq : A.arc (a i) = y i := A.covers _ hi.2 (hm' i hi.1)
    refine ⟨heq.symm ▸ hi.1,fun h => ?_⟩
    rw [h,A.base] at heq
    exact disjoint_left.mp (hg.disjoint_periodic hX (hp i)) hx (heq.symm ▸ hi.1)
  exact ⟨⟨S,A,a,ha,hv⟩,rfl,rfl,rfl⟩

end Surface
end Dulac
