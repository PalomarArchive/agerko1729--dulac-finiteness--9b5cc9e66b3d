module

public import Dulac.ReturnMap.Alphabet

@[expose] public section

/-! # Grammar of nonnegative balanced words (Lemma 6.21) -/

namespace Dulac.ReturnMap

open Filter

theorem Admissible.steps {l : Letter} (h : Admissible l) :
    Word.height [l] = 0 ∨ Word.height [l] = 1 ∨ Word.height [l] = -1 := by
  cases h <;> omega

theorem Admissible.neutral {l : Letter} (h : Admissible l) (he : Word.height [l] = 0) :
    Regular l.map ∨ Nonempty (PowerLog l.map) := by
  cases h with
  | regular _ r => exact .inl r
  | power _ r => exact .inr ⟨r⟩
  | contracting => omega
  | expanding => omega

theorem Admissible.pair {l : Letter} (h : Admissible l) (he : Word.height [l] = 1) :
    Nonempty (Paired l.map) := by
  cases h with
  | contracting _ p => exact ⟨p⟩
  | regular => omega
  | power => omega
  | expanding => omega

theorem Admissible.inverse {l : Letter} (h : Admissible l) (he : Word.height [l] = -1) :
    ∃ f, Nonempty (Paired f) ∧ ∀ᶠ x in right, f (l.map x) = x := by
  cases h with
  | expanding _ f p he => exact ⟨f,⟨p⟩,he⟩
  | regular => omega
  | power => omega
  | contracting => omega

namespace Word

theorem Nonnegative.start {w : Word} {s : ℤ} (h : Nonnegative w s) : 0 ≤ s := by
  cases w with
  | nil => exact h
  | cons _ _ => exact h.1

/-- First descent below height zero. The part preceding that step
remains nonnegative even with the baseline lowered by one. -/
theorem cut_descent (w : Word) (hm : ∀ l ∈ w, Admissible l)
    {s : ℤ} (hs : 0 ≤ s) (he : s+1+height w = 0) (hp : Nonnegative w (s+1)) :
    ∃ u l v, w = u ++ l :: v ∧ s + height u = 0 ∧ Nonnegative u s ∧
      height [l] = -1 ∧ height v = 0 ∧ Nonnegative v 0 := by
  induction w generalizing s with
  | nil => rw [height_nil] at he; omega
  | cons x w ih =>
    rw [height_cons] at he
    have hst := (hm x (by simp)).steps
    have hp' := hp.2
    by_cases h : 0 ≤ s + height [x]
    · have he' : s + 1 + height [x] = s + height [x] + 1 := by omega
      rw [he'] at hp'
      obtain ⟨u,l,v,rfl,hu,hn,hl,hv,hvv⟩ := ih (fun l hl => hm l (List.mem_cons_of_mem _ hl))
        h (by omega) hp'
      exact ⟨x::u,l,v,rfl,by rw [height_cons]; omega,⟨hs,hn⟩,hl,hv,hvv⟩
    · have he' : s + 1 + height [x] = 0 := by omega
      rw [he'] at hp'
      exact ⟨[],x,w,rfl,by simp; omega,hs,by omega,by omega,hp'⟩

inductive Grammar : Word → Prop
  | nil : Grammar []
  | atom (l : Letter) (h : Admissible l) (he : height [l] = 0) : Grammar [l]
  | join {u v : Word} : Grammar u → Grammar v → Grammar (u ++ v)
  | bracket {u : Word} (x y : Letter) (hx : Admissible x) (hy : Admissible y)
      (hp : height [x] = 1) (hn : height [y] = -1) (mid : Grammar u) :
      Grammar (x :: (u ++ [y]))

theorem grammar (w : Word) (hm : ∀ l ∈ w, Admissible l) (hz : height w = 0)
    (hn : Nonnegative w 0) : Grammar w := by
  suffices ∀ k : ℕ, ∀ w : Word, w.length = k → (∀ l ∈ w, Admissible l) →
      height w = 0 → Nonnegative w 0 → Grammar w from this _ w rfl hm hz hn
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rintro (_ | ⟨x,w⟩) hk hm hz hn
    · exact .nil
    have ha := hm x (by simp)
    have hb : ∀ l ∈ w, Admissible l := fun _ hl => hm _ (List.mem_cons_of_mem _ hl)
    rw [height_cons] at hz
    have hpos := hn.2.start
    have hp := hn.2
    rcases ha.steps with h | h | h
    · rw [h,zero_add] at hp
      exact (Grammar.atom _ ha h).join (ih _ (by simp [← hk]) w rfl hb (by omega) hp)
    · rw [h] at hp
      obtain ⟨u,l,v,rfl,hu,hn,hl,hv,hvv⟩ := cut_descent w hb (s := 0) le_rfl (by omega) hp
      have hlen : u.length + v.length + 2 = k := by simp only [List.length_cons,List.length_append] at hk; omega
      have hgu := ih _ (by omega) u rfl (fun a ha => hb a (List.mem_append_left _ ha)) (by omega) hn
      have hgv := ih _ (by omega) v rfl (fun a ha => hb a (by simp [ha])) hv hvv
      simpa only [List.cons_append,List.append_assoc,List.nil_append] using
        (Grammar.bracket x l ha (hb _ (by simp)) h hl hgu).join hgv
    · omega

end Word
end Dulac.ReturnMap
