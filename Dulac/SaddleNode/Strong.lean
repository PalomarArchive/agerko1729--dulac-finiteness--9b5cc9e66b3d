module

public import Dulac.Saddle.Change
public import Dulac.Saddle.AnalyticPrimitives

@[expose] public section

/-! # The strong analytic separatrix of a saddle-node (§2.7) -/

namespace Dulac.SaddleNode

open Filter Set Function Dulac.Saddle Dulac.Saddle.Axis
open scoped Topology ContDiff

noncomputable section

/-- The first direction is weak, the second strong. -/
structure Semi (F : Point → Point) (l : ℝ) : Prop where
  analytic : AnalyticAt ℝ F 0
  zero : F 0 = 0
  linear : ∀ v, fderiv ℝ F 0 v = (0,l*v.2)
  nz : l ≠ 0
  isolated : ∀ᶠ p in 𝓝 0, F p = 0 → p = 0

namespace Semi

variable {F : Point → Point} {l : ℝ} (h : Semi F l)
include h

theorem change (C : Change) : Semi (C.push F) l := by
  let H := fun p => fderiv ℝ C.f p (F p)
  have ha : AnalyticAt ℝ H 0 :=
    ((C.analytic.fderiv.contDiffAt (n := ω)).clm_apply h.analytic.contDiffAt).analyticAt
  have hd : fderiv ℝ H 0 = fderiv ℝ F 0 := by
    have hi := (C.analytic.fderiv.differentiableAt.hasFDerivAt.clm_apply
      h.analytic.differentiableAt.hasFDerivAt).fderiv
    unfold H
    rw [hi,C.hd.fderiv,h.zero]
    simp
  refine ⟨ha.comp_of_eq C.analytic_inv C.zero_inv,by simp [Change.push,C.zero_inv,h.zero],
    ?_,h.nz,?_⟩
  · intro p
    change fderiv ℝ (H ∘ C.g) 0 p = _
    rw [fderiv_comp _ (by rw [C.zero_inv]; exact ha.differentiableAt)
      C.hd_inv.differentiableAt,C.zero_inv,hd,C.hd_inv.fderiv]
    exact h.linear p
  · filter_upwards [C.tendsto_inv.eventually h.isolated,C.unpush_eq F,C.right] with p hi hu hr hz
    rw [hz,map_zero] at hu
    rw [hi hu.symm,C.zero] at hr
    exact hr.symm

/-- Writing the graph as x=y v(y) gives the Briot equation
y v' + v = F₁(yv,y)/F₂(yv,y) after cancelling y. -/
theorem strong :
    ∃ x : ℝ → ℝ, AnalyticAt ℝ x 0 ∧ x 0 = 0 ∧ deriv x 0 = 0 ∧
      ∀ᶠ y in 𝓝 0, deriv x y * (F (x y,y)).2 = (F (x y,y)).1 := by
  obtain ⟨g,hg,hg₀,he⟩ := analytic_difference h.analytic
  let b (p : Point) := (p.1*p.2,p.1)
  have hb : AnalyticAt ℝ b 0 := (analyticAt_fst.mul analyticAt_snd).prod analyticAt_fst
  have hb₀ : b 0 = 0 := by simp [b]
  have hb' : Tendsto b (𝓝 0) (𝓝 0) := by simpa [hb₀] using hb.continuousAt.tendsto
  let V (p : Point) := g (b p) (p.2,1)
  have hV : AnalyticAt ℝ V 0 := by
    exact (((hg.comp_of_eq hb hb₀).contDiffAt (n := ω)).clm_apply
      (show ContDiffAt ℝ ω (fun p : Point => (p.2,(1:ℝ))) 0 by fun_prop)).analyticAt
  have hz (y : ℝ) : V (0,y) = (0,l) := by
    have he : b (0,y) = 0 := by simp [b]
    simp [V,he,hg₀,h.linear]
  have h₀ : (V 0).2 ≠ 0 := (congrArg Prod.snd (hz 0)).symm ▸ h.nz
  let R := fun p => (V p).1 / (V p).2
  have hR : AnalyticAt ℝ R 0 := (analyticAt_fst.comp hV).div (analyticAt_snd.comp hV) h₀
  obtain ⟨v,hv₀,hv,hve⟩ := Briot.solve_axis (γ := 1) zero_le_one hR
    (.of_forall fun y => by simp [R,hz])
  let x := fun y => y*v y
  have hd {y : ℝ} (hy : AnalyticAt ℝ v y) : deriv x y = v y + y * deriv v y := by
    simpa [x] using ((hasDerivAt_id y).fun_mul hy.differentiableAt.hasDerivAt).deriv
  have ht : Tendsto (fun y => (y,v y)) (𝓝 0) (𝓝 (0:Point)) :=
    tendsto_id.prodMk_nhds (by simpa [hv₀] using hv.continuousAt.tendsto)
  refine ⟨x,analyticAt_id.mul hv,by simp [x],by simp [hd hv,hv₀],?_⟩
  filter_upwards [hv.eventually_analyticAt,hve,(hb'.comp ht).eventually he,
    ht.eventually (hV.continuousAt.snd.eventually_ne h₀)] with y hy he' hf hn
  have hh : deriv x y = (V (y,v y)).1 / (V (y,v y)).2 := by
    rw [hd hy]
    change y * deriv v y + 1 * v y = _ at he'
    simpa [R,add_comm] using he'
  have hF : F (x y,y) = y • V (y,v y) := by
    simp only [h.zero,sub_zero,comp_apply] at hf
    change F (b (y,v y)) = y • g (b (y,v y)) (v y,1)
    rw [hf,← map_smul]
    congr 1
    simp [b]
  rw [hF]
  change deriv x y * (y * (V (y,v y)).2) = y * (V (y,v y)).1
  rw [mul_left_comm,(eq_div_iff hn).mp hh]

end Semi
end
end Dulac.SaddleNode
