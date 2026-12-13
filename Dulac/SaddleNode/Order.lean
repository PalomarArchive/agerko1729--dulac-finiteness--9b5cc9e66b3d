module

public import Dulac.SaddleNode.Strong
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section

/-! # A finite bound on the weak order, from the strong nullcline -/

open Filter Set Function Dulac.Saddle Dulac.Saddle.Axis
open scoped Topology ContDiff

noncomputable section
namespace Dulac.SaddleNode

variable {F : Point → Point} {l : ℝ}

/-- A divisibility assertion on the weak component in analytic coordinates. -/
structure Order (F : Point → Point) (n : ℕ) where
  C : Change
  W : Point → ℝ
  analytic : AnalyticAt ℝ W 0
  eqn : ∀ᶠ p in 𝓝 0, (C.push F p).1 = p.1^n * W p

theorem Semi.initial (h : Semi F l) : ∃ o : Order F 1, o.W 0 = 0 := by
  obtain ⟨x,hx,hx₀,hx',hxs⟩ := h.strong
  let f (p : Point) := (p.1 - x p.2,p.2)
  have ha : AnalyticAt ℝ f 0 :=
    (analyticAt_fst.sub (hx.comp_of_eq analyticAt_snd rfl)).prod analyticAt_snd
  have hd {p : Point} (hx : AnalyticAt ℝ x p.2) (v : Point) :
      fderiv ℝ f p v = (v.1 - deriv x p.2 * v.2,v.2) := by
    have h₁ := (hasFDerivAt_id (𝕜 := ℝ) p).fst
    have h₂ := (hasFDerivAt_id (𝕜 := ℝ) p).snd
    have he := ((h₁.sub (hx.differentiableAt.hasDerivAt.comp_hasFDerivAt p h₂)).prodMk h₂).fderiv
    have hv := congrArg (fun L : Point →L[ℝ] Point => L v) he
    simp at hv
    exact hv
  have he : fderiv ℝ f 0 = .id ℝ Point := by
    apply ContinuousLinearMap.ext
    intro v
    rw [hd (p := 0) hx]
    simp [hx']
  let C := Change.ofTangent f ha (by simp [f,hx₀]) (he ▸ ha.differentiableAt.hasFDerivAt)
  have haxis : ∀ᶠ t in 𝓝 (0:ℝ), (C.push F (0,t)).1 = 0 := by
    filter_upwards [vertical.eventually C.right,hx.eventually_analyticAt,hxs] with t hr ht hs
    have he : C.g (0,t) = (x t,t) := by
      change f (C.g (0,t)) = (0,t) at hr
      have h₂ : (C.g (0,t)).2 = t := congrArg Prod.snd hr
      have h₁ : (C.g (0,t)).1 - x (C.g (0,t)).2 = 0 := congrArg Prod.fst hr
      rw [h₂] at h₁
      exact Prod.ext (sub_eq_zero.mp h₁) h₂
    rw [Change.push,he]
    change (fderiv ℝ f (x t,t) (F (x t,t))).1 = 0
    rw [hd (p := (x t,t)) ht]
    exact sub_eq_zero.mpr hs.symm
  have H := h.change C
  obtain ⟨W,hW,h₀,he⟩ := factor_x (analyticAt_fst.comp H.analytic) haxis
  refine ⟨⟨C,W,hW,by simpa using he⟩,?_⟩
  change W 0 = 0
  rw [h₀]
  change fderiv ℝ (fun p => (C.push F p).1) 0 (1,0) = 0
  rw [H.analytic.differentiableAt.hasFDerivAt.fst.fderiv]
  exact congrArg Prod.fst (H.linear (1,0))

lemma split {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (h₀ : f 0 = 0) :
    ∃ V : ℝ → ℝ, AnalyticAt ℝ V 0 ∧ V 0 = deriv f 0 ∧
      ∀ᶠ x in 𝓝 0, f x = x * V x := by
  obtain ⟨k,hk,hk₀,he⟩ := analytic_difference hf
  refine ⟨fun x => k x 1,((ContinuousLinearMap.apply ℝ ℝ (1:ℝ)).analyticAt _).comp hk,
    by simp [hk₀],?_⟩
  filter_upwards [he] with x hx
  simp only [h₀,sub_zero] at hx
  rw [hx]
  simpa using (k x).map_smul x (1:ℝ)

lemma Semi.nullcline (h : Semi F l) :
    ∃ q : ℝ → Point, AnalyticAt ℝ q 0 ∧ q 0 = 0 ∧
      ∀ᶠ t in 𝓝 0, (q t).1 = t ∧ (F (q t)).2 = 0 := by
  let f (p : Point) := (p.1,l⁻¹ * (F p).2)
  have ha : AnalyticAt ℝ f 0 :=
    analyticAt_fst.prod (analyticAt_const.mul (analyticAt_snd.comp h.analytic))
  have hd : fderiv ℝ f 0 = .id ℝ Point := by
    have he := ((hasFDerivAt_id (𝕜 := ℝ) (0:Point)).fst.prodMk
      (h.analytic.differentiableAt.hasFDerivAt.snd.const_mul l⁻¹)).fderiv
    apply ContinuousLinearMap.ext
    intro v
    have hv := congrArg (fun L : Point →L[ℝ] Point => L v) he
    simp [h.linear,h.nz] at hv
    exact hv
  let C := Change.ofTangent f ha (by simp [f,h.zero]) (hd ▸ ha.differentiableAt.hasFDerivAt)
  refine ⟨fun t => C.g (t,0),C.analytic_inv.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl,
    C.zero_inv,?_⟩
  filter_upwards [horizontal.eventually C.right] with t he
  change f (C.g (t,0)) = (t,0) at he
  simpa [f,h.nz] using he

end Dulac.SaddleNode
