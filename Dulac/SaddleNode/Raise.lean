module

public import Dulac.SaddleNode.Order
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-! # Increasing the order of the weak component -/

open Filter Set Function Dulac.Saddle Dulac.Saddle.Axis
open scoped Topology ContDiff

noncomputable section
namespace Dulac.SaddleNode

variable {F : Point → Point} {l : ℝ}

lemma Semi.axis (h : Semi F l) :
    ∃ Q : ℝ → ℝ, AnalyticAt ℝ Q 0 ∧ Q 0 = l ∧
      ∀ᶠ t in 𝓝 0, (F (0,t)).2 = t * Q t := by
  let f (y : ℝ) := (F (0,y)).2
  have hf : AnalyticAt ℝ f 0 :=
    (analyticAt_snd.comp h.analytic).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hd : deriv f 0 = l := by
    have hv : HasDerivAt (fun t : ℝ => ((0:ℝ),t)) (0,1) 0 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id 0)
    have he := (h.analytic.differentiableAt.hasFDerivAt.snd.comp_hasDerivAt
      (f := fun t : ℝ => ((0:ℝ),t)) 0 hv).deriv
    change deriv f 0 = (fderiv ℝ F 0 (0,1)).2 at he
    simpa [h.linear] using he
  obtain ⟨Q,ha,h₀,he⟩ := split hf (congrArg Prod.snd h.zero)
  exact ⟨Q,ha,h₀.trans hd,he⟩

private def move (k : ℕ) (u : ℝ → ℝ) (p : Point) :=
  (p.1 * Real.exp (p.1^k * u p.2), p.2)

private lemma dmove (k : ℕ) {u : ℝ → ℝ} {p : Point} (hu : AnalyticAt ℝ u p.2) (v : Point) :
    fderiv ℝ (move k u) p v =
      (Real.exp (p.1^k * u p.2) *
        (v.1*(1+k*p.1^k*u p.2) + p.1^(k+1)*deriv u p.2*v.2),v.2) := by
  have h₁ := (hasFDerivAt_id (𝕜 := ℝ) p).fst
  have h₂ := (hasFDerivAt_id (𝕜 := ℝ) p).snd
  have hd := ((h₁.mul ((h₁.pow k).mul
    (hu.differentiableAt.hasDerivAt.comp_hasFDerivAt p h₂)).exp).prodMk h₂).fderiv
  have he := congrArg (fun L : Point →L[ℝ] Point => L v) hd
  simp at he
  change fderiv ℝ (move k u) p v = _ at he
  rw [he]
  congr 1
  cases k <;> simp [pow_succ] <;> ring

lemma Order.raise (h : Semi F l) {k : ℕ} (o : Order F (k+1)) (h₀ : o.W 0 = 0) :
    Nonempty (Order F (k+2)) := by
  let Y := o.C.push F
  have H := h.change o.C
  obtain ⟨Q,hQ,hQ₀,hQe⟩ := H.axis
  have hn := hQ₀.trans_ne h.nz
  have hw : AnalyticAt ℝ (fun y => o.W (0,y)) 0 :=
    o.analytic.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  obtain ⟨u,hu,hu₀,hue⟩ := log_primitive (hw.neg.div hQ hn)
  have hE : AnalyticAt ℝ (fun p : Point => p.1^k * u p.2) 0 :=
    (analyticAt_fst.pow k).mul (hu.comp_of_eq analyticAt_snd rfl)
  have ha : AnalyticAt ℝ (move k u) 0 := (analyticAt_fst.mul hE.rexp').prod analyticAt_snd
  have hd : fderiv ℝ (move k u) 0 = .id ℝ Point := by
    apply ContinuousLinearMap.ext
    intro v
    rw [dmove (p := 0) k hu]
    simp [hu₀]
  let D := Change.ofTangent _ ha (by simp [move]) (hd ▸ ha.differentiableAt.hasFDerivAt)
  let R (p : Point) := o.W p * (1+(k:ℝ)*(p.1^k*u p.2)) + deriv u p.2 * (Y p).2
  have hR : AnalyticAt ℝ R 0 := (o.analytic.mul (analyticAt_const.add
    (analyticAt_const.mul hE))).add ((hu.deriv.comp_of_eq analyticAt_snd rfl).mul
      (analyticAt_snd.comp H.analytic))
  have hr : ∀ᶠ y in 𝓝 (0:ℝ), R (0,y) = 0 := by
    filter_upwards [hQe,hue,hQ.continuousAt.eventually_ne hn] with t he he' hne
    have hm : (k:ℝ) * (0:ℝ)^k = 0 := by cases k <;> simp
    change t * deriv u t = -o.W (0,t) / Q t - -o.W 0 / Q 0 at he'
    simp only [h₀,neg_zero,zero_div,sub_zero] at he'
    unfold R Y
    dsimp only
    rw [he,← mul_assoc,hm,zero_mul,add_zero,mul_one,← mul_assoc,mul_comm (deriv u _),
      (eq_div_iff hne).mp he',add_neg_cancel]
  obtain ⟨r,ha',_,hre⟩ := factor_x hR hr
  let V (p : Point) := r p / Real.exp (p.1^k*u p.2)^(k+1)
  have hV : AnalyticAt ℝ V 0 :=
    ha'.div (hE.rexp'.pow _) (pow_ne_zero _ (Real.exp_ne_zero _))
  have he : ∀ᶠ p in 𝓝 (0:Point), (fderiv ℝ D.f p (Y p)).1 = (D.f p).1^(k+2) * V p := by
    filter_upwards [snd_zero.eventually hu.eventually_analyticAt,o.eqn,hre] with p hp hy hr
    change (fderiv ℝ (move k u) p (Y p)).1 = (move k u p).1^(k+2) * V p
    rw [dmove k hp]
    change (Y p).1 = _ at hy
    rw [hy]
    calc
      _ = Real.exp (p.1^k*u p.2) * p.1^(k+1) * R p := by unfold R; dsimp; ring
      _ = _ := by
        rw [hr]
        unfold move V
        dsimp only
        rw [mul_pow,pow_succ _ (k+1),pow_succ _ (k+1)]
        field_simp
  refine ⟨⟨o.C.thenDo D,V ∘ D.g,hV.comp_of_eq D.analytic_inv D.zero_inv,?_⟩⟩
  filter_upwards [D.tendsto_inv.eventually he,D.right,o.C.push_thenDo D F] with p he hr hC
  rw [hC]
  rwa [hr] at he

end Dulac.SaddleNode
