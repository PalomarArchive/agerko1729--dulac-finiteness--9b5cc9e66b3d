module

public import Dulac.Dynamics.SaddleWord
public import Dulac.Dynamics.NodeWord

@[expose] public section

/-! # Reduction to the two scalar passage statements -/

namespace Dulac.Surface

open Set Filter Function
open scoped Topology

theorem elementaryWords (hr : ∀ r : ℚ, 0 < r → Saddle.Powers (r:ℝ))
    (hn : SaddleNode.Rectangles) : ElementaryWords := by
  have hs {ρ : ℝ} (hρ : 0 < ρ) : Saddle.Powers ρ := by
    by_cases hi : Irrational ρ
    · exact Saddle.powers_of_irrational hi
    obtain ⟨r,rfl⟩ := exists_rat_of_not_irrational hi
    exact hr r (Rat.cast_pos.mp hρ)
  intro X a b hX h₀ hi ha hab hd
  let L := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  let Y := L ∘ X ∘ L.symm
  have hY : AnalyticAt ℝ Y 0 :=
    (L.analyticAt _).comp (hX.comp_of_eq (L.symm.analyticAt _) (map_zero _))
  have hy₀ : Y 0 = 0 := by simp [Y,h₀]
  have hdy (v : Plane) : fderiv ℝ Y 0 v = (b*v.1,a*v.2) := by
    have hf : HasFDerivAt X (fderiv ℝ X 0) (L.symm 0) := by
      rw [map_zero]
      exact hX.differentiableAt.hasFDerivAt
    have hc := hf.comp 0 L.symm.hasFDerivAt
    rw [show fderiv ℝ Y 0 = _ from (L.hasFDerivAt.comp 0 hc).fderiv]
    change L (fderiv ℝ X 0 (L.symm v)) = _
    rw [hd]
    rfl
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · have ha' := lt_of_le_of_ne (nonneg_of_mul_nonpos_left hab hb) ha.symm
    have h : Saddle.Diagonal X a (-b) := ⟨hX,h₀,by simpa using hd,ha',neg_pos.mpr hb⟩
    exact h.localWords (hs (div_pos h.bpos h.apos))
  · have he : ∀ᶠ p in 𝓝 0, Y p = 0 → p = 0 := by
      have ht : Tendsto L.symm (𝓝 0) (𝓝 0) := by simpa using L.symm.continuous.tendsto 0
      filter_upwards [ht.eventually hi] with p hi he
      have h := hi (by simpa [Y] using he)
      simpa using h
    have h : SaddleNode.Semi Y a := ⟨hY,hy₀,by simpa using hdy,ha,he⟩
    exact LocalWords.of_linear L (h.localWords hn)
  · have ha' := lt_of_le_of_ne (nonpos_of_mul_nonpos_left hab hb) ha
    have h : Saddle.Diagonal Y b (-a) := ⟨hY,hy₀,by simpa using hdy,hb,neg_pos.mpr ha'⟩
    exact LocalWords.of_linear L (h.localWords (hs (div_pos h.bpos h.apos)))

end Dulac.Surface
