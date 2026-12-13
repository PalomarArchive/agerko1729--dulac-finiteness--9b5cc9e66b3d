module

public import Dulac.Dynamics.GateWord
public import Dulac.Dynamics.TrackPassage
public import Dulac.Dynamics.DiagonalWords

@[expose] public section

/-!
# From accumulating polynomial cycles to one return word

This reduction uses two analytic inputs. The first is the local
passage theorem at real analytic saddles and saddle-nodes. The
second is trichotomy of words in the analytic alphabet. Neither
input is implied by the topological and geometric argument.
-/

namespace Dulac.Surface

open Set Filter Function ReturnMap
open scoped Topology

variable {V : Phase}

private theorem isolated_field {P Q : Poly} (h : (Resolution.zeros P Q).Finite) :
    ∀ᶠ v in 𝓝 (0:Plane), field P Q v = 0 → v = 0 := by
  let S := {v : Plane | field P Q v = 0}
  have hs : S.Finite := by
    let f := fun z : ℂ × ℂ => (z.1.re, z.2.re)
    apply (h.image f).subset
    intro x hx
    exact ⟨_,(real_zero P Q x).mpr hx,rfl⟩
  have hsub : (S \ {0}).Finite := hs.subset sdiff_subset
  filter_upwards [hsub.isClosed.isOpen_compl.mem_nhds (show (0:Plane) ∉ S \ {0} by simp)]
    with v hv hzero
  by_contra hn
  exact hv ⟨hzero,hn⟩

theorem GraphLimit.patch_words (g : GraphLimit V) (h : ElementaryWords) (p : g.Vertices) :
    ∃ B : Patch V.D p.val, B.Models V.X ∧ LocalWords B.model := by
  have hx := g.domain p.property.1
  obtain ⟨B,hm,_,hf,he⟩ := g.resolved p.val hx
  have hzero := (B.zero_iff hm hx).mp p.property.2
  have htri := he.resolve_left (not_not_intro hzero)
  obtain ⟨C,L,⟨a,b,ha,hab,hD⟩,hc,hfield⟩ := B.saddle_at_limit V.smooth.locallyLipschitz
    V.compact hm p.property.2 htri g.tendsto (fun i => (g.cycle i).1)
    (fun i => (g.cycle i).2.1.trans subset_closure) p.property.1
  have hbase : C.coord p.val = 0 := by simp [hc,B.c0]
  have hz : C.field 0 = 0 := by simpa only [hbase] using C.eq_zero p.property.2
  have ht : Tendsto L.symm (𝓝 0) (𝓝 0) := by simpa using L.symm.continuous.tendsto (0:Plane)
  have hi : ∀ᶠ v in 𝓝 (0:Plane), C.field v = 0 → v = 0 := by
    filter_upwards [ht.eventually (isolated_field hf),ht.eventually (B.ar.continuousAt.eventually_ne B.nz)]
      with v hv hn heq
    have hz' : B.model (L.symm v) = 0 := by simpa [hfield] using heq
    have hm' := hv ((smul_eq_zero.mp hz').resolve_left hn)
    simpa using hm'
  have han : AnalyticAt ℝ C.field 0 := by
    rw [hfield]
    exact (L.analyticAt _).comp (B.analytic_model.comp_of_eq (L.symm.analyticAt _) (map_zero _))
  rw [hbase] at hD
  have hlocal := h _ a b han hz hi ha hab hD
  rw [hfield] at hlocal
  exact ⟨B,hm,hlocal.of_linear L⟩

namespace GraphLimit

variable (g : GraphLimit V)

/-- The extraction only uses the local passage property at those
vertices which actually occur in the graph. -/
theorem isolated_return_word
    (h : ∀ p : g.Vertices, ∃ B : Patch V.D p.val, B.Models V.X ∧ LocalWords B.model) :
    ∃ w : Word, (∀ l ∈ w, Admissible l) ∧ w.height = 0 ∧
      (∃ᶠ t in right, IsolatedFixed w.run t) ∧ ¬Trichotomy w.run := by
  choose B hm hlocal using h
  unfold LocalWords at hlocal
  choose W hW S T hIn hOut hw using hlocal
  choose U J using fun p => (B p).exists_window (hm p) (hW p)
  let A := g.routes
  have hd (e : g.Edges) := (A e).ode
  have hreg (e : g.Edges) := (A e).regular V.smooth.locallyLipschitz
  have hD (e : g.Edges) (t : ℝ) := g.domain ((A e).mem_graph t)
  have hbound (e : g.Edges) : ∃ m : ℝ,
      (∀ t, m < t → (B (A e).target).coord ((A e).curve t) ∈ S (A e).target) ∧
      (∀ t, t < -m → (B (A e).source).coord ((A e).curve t) ∈ T (A e).source) := by
    have hi := hIn _ _ ((J (A e).target).approaches (A e).arrive (hd e) (hD e) (hreg e))
    have ho := hOut _ _ ((J (A e).source).approaches (A e).depart (hd e) (hD e) (hreg e))
    obtain ⟨a,ha⟩ := eventually_atTop.mp hi
    obtain ⟨b,hb⟩ := eventually_atBot.mp ho
    refine ⟨max a (-b),fun t ht => ha _ ((le_max_left _ _).trans ht.le),fun t ht => hb t ?_⟩
    linarith [le_max_right a (-b)]
  choose m h₁ h₂ using hbound
  obtain ⟨I⟩ := g.itinerary A U (fun p => (J p).isOpen) (fun p => (J p).mem) m
  apply I.isolated_return_word
  intro e
  let p := (A e).target
  let e' := I.next e
  have hp : (A e').source = p := I.vertex e
  have hi := h₁ e _ ((le_abs_self _).trans_lt (I.late e))
  have ho := h₂ e' _ ((I.early e').trans_le (neg_le_neg (le_abs_self _)))
  have hs := I.start e'
  rw [hp] at ho hs
  let F := I.arrival e
  let H := I.departure e'
  have hK (i : ℕ) := (g.cycle i).2.1
  have hσ := (J p).transverse F hK (I.stop e) (hD e _)
  have hτ := (J p).transverse H hK hs (hD e' _)
  obtain ⟨w,hw',hpass⟩ := hw p _ _ hσ hτ
    (by simpa only [comp_apply,F.chart.base] using hi)
    (by simpa only [comp_apply,H.chart.base] using ho)
  exact ⟨w,hw',(J p).tracks V.smooth.continuous F H (I.pos_arrive e) (I.pos_depart e')
    hK (I.passages.mono fun i hi => hi e) hpass⟩

end GraphLimit

theorem dulacFiniteness_of_words (hloc : ElementaryWords)
    (htri : ∀ w : Word, (∀ l ∈ w, Admissible l) → w.height = 0 → Trichotomy w.run) :
    DulacFiniteness := by
  apply dulacFiniteness_of_no_graph
  intro V g
  obtain ⟨w,hw,he,_,hn⟩ := g.isolated_return_word (g.patch_words hloc)
  exact hn (htri w hw he)

theorem dulacFiniteness_of_balanced (hloc : ElementaryWords)
    (hrep : Word.BalancedRepresentations {l | Admissible l}) : DulacFiniteness :=
  dulacFiniteness_of_words hloc (fun w hw _ => Word.trichotomy hrep w hw)

end Dulac.Surface
