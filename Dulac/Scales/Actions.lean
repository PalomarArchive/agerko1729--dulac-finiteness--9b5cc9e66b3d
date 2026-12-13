module

public import Dulac.Scales.Insert

@[expose] public section

/-!
# Adjoining the exponential of a represented action (§6.2)

Allow signed monomial powers at intermediate stages. Subtract multiples
of earlier actions until the remainder is bounded or its magnitude fits
strictly between two successive scales. This needs no simultaneous
implicit equation for the old units. Earlier logarithmic magnitudes can
be kept unchanged when the new scale is inserted.
-/

namespace Dulac.Scales

open Dulac.Algebra Dulac.ReturnMap Filter
open scoped Topology

noncomputable section

variable {G : Graph} {f : Germ}

def Below (G : Graph) (k : ℕ) (f : Germ) := ∀ i, k ≤ i.val → Ratio f (G.L i) 0

theorem Below.neg {k : ℕ} (h : Below G k f) : Below G k (-f) :=
  fun i hi => by simpa using (h i hi).neg_left

theorem below_of_cut {j : Fin G.n} (h : Ratio f (G.L j) 0) : Below G j.val f := by
  intro i hi
  rcases (show j ≤ i from hi).eq_or_lt with rfl | hlt
  · exact h
  · simpa using h.trans (G.ordered.slow hlt) (G.ordered.top j)

theorem insert_after {j : Fin G.n} (ht : Diverges f)
    (hf : Below G (j.val+1) f) (hj : Ratio (G.L j) f 0) : Between G j.succ f := by
  refine ⟨ht,?_,hf⟩
  intro i hi
  rcases (show i ≤ j by exact Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hlt
  · exact hj
  · simpa using (G.ordered.slow hlt).trans hj (G.ordered.top j)

private theorem of_signs {k : ℕ} (hG : Anchored G)
    (pos : ∀ u, Rep G u → Diverges u → Below G k u → Achieves G (fun H => Exps H u))
    (h : Rep G f) (hf : Below G k f) : Achieves G (fun H => Exps H f) := by
  rcases h.classify with ⟨c,hc⟩ | hp | hn
  · obtain ⟨H,he,ha,hb⟩ := h.bounded hG hc
    exact ⟨H,he,ha,hb.exps⟩
  · exact pos _ h hp hf
  · obtain ⟨H,he,ha,hb⟩ := pos _ h.neg hn hf.neg
    exact ⟨H,he,ha,by simpa using hb.neg⟩

theorem adjoin_below (hG : Anchored G) (k : ℕ) (hk : k ≤ G.n)
    (h : Rep G f) (hf : Below G k f) : Achieves G (fun H => Exps H f) := by
  induction k generalizing f with
  | zero =>
    refine of_signs hG ?_ h hf
    intro u hu ht hl
    have hb : Between G 0 u := ⟨ht,fun i hi => (Nat.not_lt_zero _ hi).elim,hl⟩
    exact hb.achieve hG hu
  | succ k ih =>
    refine of_signs hG ?_ h hf
    intro u hu ht hl
    let j : Fin G.n := ⟨k,hk⟩
    by_cases hj : j.val = 0
    · exact (insert_after ht hl (hu.faster ht j hj)).achieve hG hu
    obtain ⟨A,hA⟩ := hG j hj
    have hAt := hA.rate.diverges zero_lt_one (G.ordered.top j)
    rcases hu.compare hA.action ht hAt with h₁ | h₂ | ⟨c,_,h₃⟩
    · have he : Ratio u (G.L j) 0 := by simpa using h₁.trans hA.rate hAt
      exact ih (Nat.le_of_succ_le hk) hu (below_of_cut he)
    · have he : Ratio (G.L j) u 0 := by simpa using (hA.rate.inv one_ne_zero).trans h₂ hAt
      exact (insert_after ht hl he).achieve hG hu
    · let v := fun t => c * A t
      have he : Ratio (u-v) (G.L j) 0 := by
        simpa [v] using (h₃.trans hA.rate hAt).sub (hA.rate.const_mul c)
      obtain ⟨H,hext,ha,hb⟩ := ih (Nat.le_of_succ_le hk)
        (hu.sub (hA.action.const_mul c)) (below_of_cut he)
      have hv : Exps H v := (Exps.carry hA.exp hext).scale c
      refine ⟨H,hext,ha,?_⟩
      simpa only [sub_add_cancel] using (show Exps H (u-v) from hb).add hv

/-- All real exponential multiples of the new action become
represented on a single refinement. -/
theorem Rep.adjoin (h : Rep G f) (hG : Anchored G) : Achieves G (fun H => Exps H f) :=
  adjoin_below hG G.n le_rfl h (fun i hi => (i.isLt.not_ge hi).elim)

end
end Dulac.Scales
