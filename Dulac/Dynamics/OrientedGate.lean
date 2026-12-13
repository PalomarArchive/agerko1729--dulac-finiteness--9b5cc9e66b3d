module

public import Dulac.Dynamics.Gate
public import Mathlib.Order.Filter.Ultrafilter.Basic

@[expose] public section

/-!
# Orienting finitely many section coordinates coherently

A fixed ultrafilter refining the natural sequence filter chooses
one of the two sides at every gate. Each finite conjunction of
these choices is realized infinitely often.
-/

namespace Dulac.Surface

open Set Filter Function TopologicalSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : E → E} {D S : Set E} {K : ℕ → NonemptyCompacts E} {x : E}

noncomputable section

def selected : Ultrafilter ℕ := Ultrafilter.of atTop

theorem selected_le : (selected : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

def SectionAt.reflect (A : SectionAt X D S x) : SectionAt X D S x where
  height := A.height
  arc := A.arc ∘ Neg.neg
  coord := -A.coord
  base := by simp [A.base]
  height_an := A.height_an
  tr := A.tr
  arc_an := A.arc_an.comp_of_eq analyticAt_id.neg (neg_zero)
  coord_an := A.coord_an.neg
  maps := by
    have ht : Tendsto (fun a : ℝ => -a) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0:ℝ)
    filter_upwards [ht.eventually A.maps] with a ha
    exact ⟨ha.1, by simp [ha.2.1], fun hm => continuous_neg.continuousAt (ha.2.2 hm)⟩
  level := A.level
  covers := fun y hy hm => by simpa using A.covers y hy hm
  transversal := A.transversal
  single := A.single
  on_level := A.on_level

def Gate.reflect (A : Gate X D K x) : Gate X D K x where
  locus := A.locus
  chart := A.chart.reflect
  seq := fun i => -A.seq i
  tends := by simpa using A.tends.neg
  visits := by simpa [SectionAt.reflect] using A.visits

def Gate.Oriented (A : Gate X D K x) : Prop := ∀ᶠ i in selected, 0 < A.seq i

theorem Gate.oriented (A : Gate X D K x) : ∃ B : Gate X D K x, B.Oriented := by
  have h : ∀ᶠ i in selected, A.seq i < 0 ∨ 0 < A.seq i :=
    (A.visits.filter_mono selected_le).mono fun _ hi => hi.2.lt_or_gt
  rcases Ultrafilter.eventually_or.mp h with hn | hp
  · exact ⟨A.reflect,hn.mono fun _ h => neg_pos.mpr h⟩
  · exact ⟨A,hp⟩

theorem Gate.Oriented.tends {A : Gate X D K x} (h : A.Oriented) :
    Tendsto A.seq selected (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨A.tends.mono_left selected_le,h⟩

end
end Dulac.Surface
