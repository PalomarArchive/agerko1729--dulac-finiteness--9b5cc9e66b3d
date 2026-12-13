module

public import Dulac.Recovery.Presentation

@[expose] public section

/-!
# Linear operations on presentations
-/

noncomputable section

namespace Dulac.Recovery.Presentation

variable {G : Grid} {w : Weights} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] (p q : Presentation G w E)

/-- Scale values and majorants at once. -/
def scale (a : ℂ) : Presentation G w E where
  f i z := a • p.f i z
  bound i := ‖a‖ * p.bound i
  norm_le i z hz := by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (p.norm_le i z hz) (norm_nonneg _)
  holo i := (p.holo i).const_smul a
  restriction i := a • p.restriction i
  onCore i z := by rw [map_smul,p.onCore]
  summable := by simpa only [mul_left_comm] using p.summable.mul_left ‖a‖

lemma cost_scale (a : ℂ) : (p.scale a).cost = ‖a‖ * p.cost := by
  simp only [cost,scale,← tsum_mul_left,mul_left_comm]

/-- Add summands at each index. -/
def plus : Presentation G w E where
  f i z := p.f i z + q.f i z
  bound i := p.bound i + q.bound i
  norm_le i z hz := (norm_add_le _ _).trans (add_le_add (p.norm_le i z hz) (q.norm_le i z hz))
  holo i := (p.holo i).add (q.holo i)
  restriction i := p.restriction i + q.restriction i
  onCore i z := by rw [map_add,p.onCore,q.onCore]
  summable := by simpa only [mul_add] using p.summable.add q.summable

lemma cost_plus : (p.plus q).cost = p.cost + q.cost := by
  simpa only [plus,cost,mul_add] using p.summable.tsum_add q.summable

variable [CompleteSpace E]

lemma coeff_scale (a : ℂ) (x : ℝ) : (p.scale a).coeff x = a • p.coeff x := by
  simpa only [coeff,part,scale,map_smul] using
    ((p.summable_part_norm x).of_norm.hasSum.const_smul a).tsum_eq

lemma value_scale (a : ℂ) {z : ℂ} (hz : z ∈ w.common) : (p.scale a).value z = a • p.value z :=
  ((p.summable_norm hz).of_norm.hasSum.const_smul a).tsum_eq

lemma coeff_plus (x : ℝ) : (p.plus q).coeff x = p.coeff x + q.coeff x := by
  simpa only [coeff,part,plus,map_add] using
    (p.summable_part_norm x).of_norm.tsum_add (q.summable_part_norm x).of_norm

lemma value_plus {z : ℂ} (hz : z ∈ w.common) : (p.plus q).value z = p.value z + q.value z :=
  (p.summable_norm hz).of_norm.tsum_add (q.summable_norm hz).of_norm

end Dulac.Recovery.Presentation
