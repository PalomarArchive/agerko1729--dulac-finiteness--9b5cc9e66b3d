module

public import Dulac.ReturnMap.Grammar
public import Dulac.Scales.Inverse

@[expose] public section

/-! # Representation and strict sign for admissible words (Theorems 6.28 and 6.31) -/

namespace Dulac.ReturnMap

open Filter Function Scales

theorem realizes_bracket {f g u v : Map} (P : Paired f) (Q : Paired g)
    (hf : Tendsto f right right) (hu : Tendsto u right right) (hv : Tendsto v right right)
    (he : ∀ᶠ x in right, g (v x) = x)
    (hr : PowerRate u) (hu' : Realizes u) :
    PowerRate (v ∘ u ∘ f) ∧ Realizes (v ∘ u ∘ f) := by
  obtain ⟨a,ha,hl⟩ := hr.after_pair hu P hf
  have hmid := hu.comp hf
  have ht := hv.comp hmid
  have hrate := Q.inverse_rate P.A.rank ha hmid ht (hmid.eventually he) hl
  exact ⟨hrate, realizes_inverse Q (hu'.comp (realizes_paired P)) ht (hmid.eventually he) hrate⟩

namespace Word

theorem Grammar.realize {w : Word} (h : Grammar w) : PowerRate w.run ∧ Realizes w.run := by
  induction h with
  | nil => exact ⟨.id,fun _ _ ha hs => ha.achieve hs⟩
  | atom l h he =>
    rcases h.neutral he with h | hP
    · exact ⟨⟨1,one_pos,h.lead⟩,realizes_regular h⟩
    · obtain ⟨P⟩ := hP
      exact ⟨⟨P.ρ,P.rpos,P.c,P.pos,P.lead⟩,realizes_power P⟩
  | join _ _ ih ij =>
    rw [run_append]
    exact ⟨ij.1.comp ih.1 (inc _).tends,ij.2.comp ih.2⟩
  | @bracket u x y hx hy hp hn _ ih =>
    obtain ⟨P⟩ := hx.pair hp
    obtain ⟨f,⟨Q⟩,he⟩ := hy.inverse hn
    rw [run,run_append]
    change PowerRate (y.map ∘ run u ∘ x.map) ∧ Realizes (y.map ∘ run u ∘ x.map)
    exact realizes_bracket P Q x.inc.tends (inc u).tends y.inc.tends he ih.1 ih.2

/-- Displacement on a separated graph, with a concrete chamber numerator. -/
theorem chamberRepresentation (w : Word) (h : ∀ l ∈ w, Admissible l)
    (hz : height w = 0) (hn : Nonnegative w 0) : ChamberRepresentation (run w) :=
  (grammar w h hz hn).realize.2.chamber

theorem balanced_representations : BalancedRepresentations {l | Admissible l} :=
  fun w hw hz hn => (chamberRepresentation w hw hz hn).represented

/-- Arbitrary total height and arbitrary prefix heights are allowed. -/
theorem admissible_trichotomy (w : Word) (h : ∀ l ∈ w, Admissible l) : Trichotomy (run w) :=
  trichotomy balanced_representations w h

theorem admissible_no_isolated_fixed (w : Word) (h : ∀ l ∈ w, Admissible l) :
    ∀ᶠ t in right, ¬ IsolatedFixed (run w) t := (admissible_trichotomy w h).no_isolated_fixed

end Word
end Dulac.ReturnMap
