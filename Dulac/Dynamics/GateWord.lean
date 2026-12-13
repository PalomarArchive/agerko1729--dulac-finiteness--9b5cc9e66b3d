module

public import Dulac.Dynamics.Itinerary
public import Dulac.Dynamics.RegularGate
public import Dulac.Dynamics.LocalWords

@[expose] public section

/-!
# Composition of the letters of an itinerary

A closed itinerary whose local vertex passages have admissible
representatives gives a word with isolated positive fixed points
arbitrarily close to zero. Its total height must vanish.
-/

namespace Dulac.Surface

open Set Filter Function TopologicalSpace ReturnMap
open scoped Topology

namespace Gate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : E → E} {D : Set E} {K : ℕ → NonemptyCompacts E} {x y z : E}
  {A : Gate X D K x} {B : Gate X D K y} {C : Gate X D K z}

def WordTo (A : Gate X D K x) (B : Gate X D K y) : Prop :=
  ∃ w : Word, (∀ l ∈ w, Admissible l) ∧ A.Tracks B w.run

theorem WordTo.trans (h : A.WordTo B) (k : B.WordTo C) : A.WordTo C := by
  obtain ⟨u,hu,htr⟩ := h
  obtain ⟨v,hv,htr'⟩ := k
  refine ⟨u ++ v,fun l hl => (List.mem_append.mp hl).elim (hu l) (hv l),?_⟩
  rw [Word.run_append]
  exact htr.trans htr'

theorem WordTo.of_regular {f : ℝ → ℝ} (h : Regular f) (ht : A.Tracks B f) : A.WordTo B :=
  ⟨[h.letter],by simpa using h.admissible,ht⟩

end Gate

namespace GraphLimit

variable {V : Phase} {g : GraphLimit V} {A : g.Routes} {U : g.Vertices → Set V.E}
  {m : g.Edges → ℝ} (I : g.Itinerary A U m)

theorem Itinerary.edge_word (e : g.Edges) : (I.departure e).WordTo (I.arrival e) := by
  have hlt := (I.early e).trans ((neg_le_self (abs_nonneg _)).trans_lt (I.late e))
  obtain ⟨f,hf,hf₀,hd,ht⟩ := Gate.regular_map (I.departure e) (I.arrival e)
    (I.pos_depart e) (I.pos_arrive e) g.resolved.atlas
    (fun i => (g.cycle i).1) (fun i => (g.cycle i).2.1)
    (A e).ode (fun t => g.domain ((A e).mem_graph t)) hlt
  exact Gate.WordTo.of_regular ⟨f,hf,hf₀,hd,.rfl⟩ ht

theorem Itinerary.return_word
    (h : ∀ e, (I.arrival e).WordTo (I.departure (I.next e))) :
    ∃ e, (I.departure e).WordTo (I.departure e) := by
  let R (e s : g.Edges) := (I.departure e).WordTo (I.departure s)
  have hstep (e : g.Edges) : R e (I.next e) := (I.edge_word e).trans (h e)
  have hiter (n : ℕ) (e : g.Edges) : R e (I.next^[n+1] e) := by
    induction n with
    | zero => exact hstep e
    | succ n ih =>
      rw [iterate_succ_apply']
      exact ih.trans (hstep _)
  obtain ⟨e,n,hn,he⟩ := I.cyclic
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hclose := hiter k e
  rw [show I.next^[k+1] e = e from he] at hclose
  exact ⟨e,hclose⟩

theorem Itinerary.isolated_return_word
    (h : ∀ e, (I.arrival e).WordTo (I.departure (I.next e))) :
    ∃ w : Word, (∀ l ∈ w, Admissible l) ∧ w.height = 0 ∧
      (∃ᶠ t in right, IsolatedFixed w.run t) ∧ ¬Trichotomy w.run := by
  obtain ⟨e,w,hw,htr⟩ := I.return_word h
  have hn := htr.not_trichotomy V.smooth.continuous g.cycle (I.pos_depart e)
  have he : w.height = 0 := by
    rcases lt_trichotomy w.height 0 with h | h | h
    · exact (hn (Or.inr (Or.inl (Word.above h)))).elim
    · exact h
    · exact (hn (Or.inr (Or.inr (Word.below h)))).elim
  refine ⟨w,hw,he,?_,hn⟩
  intro hnot
  obtain ⟨i,hi,he⟩ := ((htr.isolation V.smooth.continuous g.cycle).and
    ((I.pos_depart e).tends.eventually hnot)).exists
  exact he hi

end GraphLimit
end Dulac.Surface
