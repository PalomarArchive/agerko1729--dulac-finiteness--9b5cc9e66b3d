module

public import Dulac.Dynamics.GateExit
public import Dulac.Dynamics.OrientedGate
public import Dulac.Surface.Limit

@[expose] public section

/-!
# A finite cyclic itinerary in the resolved graph

The vertex neighbourhoods can be prescribed in advance. The outer
and inner cuts can be taken arbitrarily far along each tail. Arrival
takes place at the inner gate. The next departure is chosen by first
exit from the outer disc. Finitely many choices suffice, so one
successor function works along an infinite subfamily. Its periodic
points supply closed itineraries.
-/

namespace Dulac.Surface.GraphLimit

open Set Function Filter Vertex
open scoped Topology

noncomputable section
variable {V : Phase} (g : GraphLimit V)

abbrev Edges := Vertex.Edges V.X g.G
abbrev Vertices := Vertex.Points V.X g.G

instance : Finite g.Edges := g.graph.2.2.2.2.1.to_subtype
instance : Finite g.Vertices := g.graph.2.2.1.to_subtype
instance : Nonempty g.Edges := g.graph.2.2.2.1.to_subtype

abbrev Routes := ∀ s : g.Edges, Route V.X g.G s

def routes : g.Routes := fun s => Classical.choice (route_exists s)

theorem gate {x : V.E} (hx : x ∈ g.G) (hn : V.X x ≠ 0) : ∃ A : Gate V.X V.D g.K x, A.Oriented := by
  obtain ⟨B,hm,hs,_⟩ := g.resolved.terminal _ (g.domain hx)
  obtain ⟨_,⟨A⟩⟩ := B.exists_section (g.domain hx) hm hs hn
  obtain ⟨A',_⟩ := A.gate V.smooth.locallyLipschitz V.compact
    (fun i => (g.cycle i).1) (fun i => (g.cycle i).2.1) g.tendsto g.graph hx
  exact A'.oriented

/-- One ordered pair of gates per edge, with an outgoing successor
for every arrival. All the indicated passages occur on the selected
sequence, confined to the prescribed vertex neighbourhoods. -/
structure Itinerary (A : g.Routes) (U : g.Vertices → Set V.E) (m : g.Edges → ℝ) where
  leave : g.Edges → ℝ
  arrive : g.Edges → ℝ
  early : ∀ e, leave e < -|m e|
  late : ∀ e, |m e| < arrive e
  departure : ∀ e, Gate V.X V.D g.K ((A e).curve (leave e))
  arrival : ∀ e, Gate V.X V.D g.K ((A e).curve (arrive e))
  pos_depart : ∀ e, (departure e).Oriented
  pos_arrive : ∀ e, (arrival e).Oriented
  start : ∀ e, (A e).curve (leave e) ∈ U (A e).source
  stop : ∀ e, (A e).curve (arrive e) ∈ U (A e).target
  next : g.Edges → g.Edges
  vertex : ∀ e, (A (next e)).source = (A e).target
  passages : ∀ᶠ i in selected, ∀ e, Runs V.X ((g.K i : Set V.E) ∩ U (A e).target)
    ((arrival e).point i) ((departure (next e)).point i)

private theorem before_cut {f : ℝ → ℝ} {m r t : ℝ} (h : Cut f r t) (hm : r < f m) : m < t := by
  by_contra! hn
  rcases hn.eq_or_lt with rfl | hlt
  · exact hm.ne' h.eq
  · exact hm.not_gt (h.after m hlt)

theorem itinerary (A : g.Routes) (U : g.Vertices → Set V.E) (ho : ∀ p, IsOpen (U p))
    (hU : ∀ p, p.val ∈ U p) (m : g.Edges → ℝ) : Nonempty (g.Itinerary A U m) := by
  have hX := V.smooth.locallyLipschitz
  have hdiag (p : g.Vertices) : ∃ B : Chart V.X (closure V.D) p.val, B.Diagonal := by
    obtain ⟨_,_,_,B,_,hb,_⟩ := g.saddle p.property.1 p.property.2
    exact ⟨B,hb.diagonal⟩
  choose B hB using hdiag
  have hd := discs_eventually hX V.compact g.domain g.graph g.resolved.finite B hB A
  have hu (p : g.Vertices) := (B p).shrink V.compact ((ho p).mem_nhds (hU p))
  have hpos (p : g.Vertices) (e : g.Edges) (t : ℝ) : 0 < (B p).scale ((A e).curve t) :=
    (B p).scale_pos (g.domain ((A e).mem_graph t))
      (fun he => (A e).regular hX t (by rw [he,p.property.2]))
  have hc (e : g.Edges) : ∀ᶠ r in 𝓝 (0:ℝ), r < (B (A e).target).scale ((A e).curve |m e|) ∧
      r < (B (A e).source).scale ((A e).curve (-|m e|)) :=
    inter_mem (Iio_mem_nhds (hpos _ _ _)) (Iio_mem_nhds (hpos _ _ _))
  have hh : Tendsto (fun r : ℝ => r/2) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).div_const 2
  have he := hd.and ((hh.eventually hd).and ((eventually_all.mpr hu).and (eventually_all.mpr hc)))
  obtain ⟨r,⟨hR,hR',hsh,hbig⟩,hr⟩ :=
    ((he.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  change 0 < r at hr
  let H := hR hr
  let J := hR' (half_pos hr)
  have hloc (p : g.Vertices) : H.disk p ⊆ U p := fun _ hy => hsh p _ hy.1 hy.2
  have h₁ (e : g.Edges) : H.leave e < -|m e| := by
    have hlt := before_cut (H.leave_cut e) (hbig e).2
    linarith
  have h₂ (e : g.Edges) : |m e| < J.arrive e :=
    before_cut (J.arrive_cut e) ((half_lt_self hr).trans (hbig e).1)
  have hdepart (e : g.Edges) := g.gate ((A e).mem_graph (H.leave e)) ((A e).regular hX (H.leave e))
  have harrive (e : g.Edges) := g.gate ((A e).mem_graph (J.arrive e)) ((A e).regular hX (J.arrive e))
  choose O hO using hdepart
  choose I hI using harrive
  have hstart (e : g.Edges) := hloc (A e).source
    ⟨g.domain ((A e).mem_graph (H.leave e)),(H.departure_scale e).le⟩
  have hin (e : g.Edges) := (J.arrival_scale e).trans_lt (half_lt_self hr)
  have hstop (e : g.Edges) := hloc (A e).target ⟨g.domain ((A e).mem_graph (J.arrive e)),(hin e).le⟩
  have hnext (e : g.Edges) : ∃ a, (A a).source = (A e).target ∧
      ∀ᶠ i in selected, Runs V.X ((g.K i : Set V.E) ∩ U (A e).target) ((I e).point i) ((O a).point i) := by
    have hout : ∃ y ∈ (g.G : Set V.E), y ∉ H.disk (A e).target :=
      ⟨_, (A e).mem_graph |m e|,fun hh => (hbig e).1.not_ge hh.2⟩
    have he := H.eventually_passes (A e).target hX V.compact g.tendsto g.graph
      (fun i => (g.cycle i).1) (fun i => (g.cycle i).2.1) (ho _) (hloc _)
      (I e) ((A e).mem_graph _) (hin e) hout O
    obtain ⟨s,hs⟩ := Ultrafilter.eventually_exists_iff.mp (he.filter_mono selected_le)
    exact ⟨s,hs.exists.choose_spec.1,hs.mono fun _ h => h.2⟩
  choose k hk hk' using hnext
  exact ⟨⟨H.leave,J.arrive,h₁,h₂,O,I,hO,hI,hstart,hstop,k,hk,eventually_all.mpr hk'⟩⟩

variable {g} {A : g.Routes} {U : g.Vertices → Set V.E} {m : g.Edges → ℝ}

theorem Itinerary.cyclic (I : g.Itinerary A U m) : ∃ e n, 0 < n ∧ I.next^[n] e = e := by
  let u := Classical.ofNonempty (α := g.Edges)
  obtain ⟨a,b,he,hn⟩ := not_injective_iff.mp (not_injective_infinite_finite (fun n => I.next^[n] u))
  have hh (a b : ℕ) (hab : a < b) (he : I.next^[a] u = I.next^[b] u) :
      ∃ e n, 0 < n ∧ I.next^[n] e = e := by
    refine ⟨I.next^[a] u,b-a,Nat.sub_pos_of_lt hab,?_⟩
    rw [← iterate_add_apply,Nat.sub_add_cancel hab.le,he]
  rcases hn.lt_or_gt with h | h
  · exact hh _ _ h he
  · exact hh _ _ h he.symm

end
end Dulac.Surface.GraphLimit
