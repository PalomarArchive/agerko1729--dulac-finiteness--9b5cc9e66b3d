module

public import Dulac.Saddle.Change
public import Dulac.Saddle.AnalyticPrimitives

@[expose] public section

/-! # Straightening the two saddle graphs and dividing by the first speed -/

noncomputable section

open Set Filter Topology

namespace Dulac.Saddle
open Axis

private def straighten (x y : ℝ → ℝ) (p : Point) := (p.1 - x p.2,p.2 - y p.1)

private lemma d_straighten {x y : ℝ → ℝ} {p : Point} (hx : AnalyticAt ℝ x p.2)
    (hy : AnalyticAt ℝ y p.1) (v : Point) :
    fderiv ℝ (straighten x y) p v = (v.1 - deriv x p.2 * v.2,v.2 - deriv y p.1 * v.1) := by
  have h₁ := (hasFDerivAt_id (𝕜 := ℝ) p).fst
  have h₂ := (hasFDerivAt_id (𝕜 := ℝ) p).snd
  have hd := ((h₁.sub (hx.differentiableAt.hasDerivAt.comp_hasFDerivAt p h₂)).prodMk
    (h₂.sub (hy.differentiableAt.hasDerivAt.comp_hasFDerivAt p h₁))).fderiv
  have he := congrArg (fun f : Point →L[ℝ] Point ↦ f v) hd
  simp at he
  exact he

namespace Diagonal

variable {F : Point → Point} {a b : ℝ} (h : Diagonal F a b)
include h

theorem invariant_axes :
    ∃ C : Change, (∀ᶠ t in 𝓝 (0:ℝ), (C.push F (t,0)).2 = 0) ∧
      (∀ᶠ t in 𝓝 (0:ℝ), (C.push F (0,t)).1 = 0) := by
  obtain ⟨x,hx,hx₀,hx',hxs⟩ := h.stable
  obtain ⟨y,hy,hy₀,hy',hys⟩ := h.unstable
  have ha : AnalyticAt ℝ (straighten x y) 0 :=
    (analyticAt_fst.sub (hx.comp_of_eq analyticAt_snd rfl)).prod
      (analyticAt_snd.sub (hy.comp_of_eq analyticAt_fst rfl))
  have h₀ : straighten x y 0 = 0 := by simp [straighten,hx₀,hy₀]
  have hd : HasFDerivAt (straighten x y) (.id ℝ Point) 0 := by
    have hh : fderiv ℝ (straighten x y) 0 = .id ℝ Point := by
      apply ContinuousLinearMap.ext
      intro v
      rw [d_straighten (p := 0) hx hy]
      simp [hx',hy']
    rw [←hh]; exact ha.differentiableAt.hasFDerivAt
  let C := Change.ofTangent _ ha h₀ hd
  have he : ∀ᶠ p in 𝓝 (0:Point),
      (p.2 = 0 → (C.push F p).2 = 0) ∧ (p.1 = 0 → (C.push F p).1 = 0) := by
    filter_upwards [C.right,(snd_zero.comp C.tendsto_inv).eventually (hx.eventually_analyticAt.and hxs),
      (fst_zero.comp C.tendsto_inv).eventually (hy.eventually_analyticAt.and hys)] with p hr hX hY
    let q := C.g p
    change straighten x y q = p at hr
    change ((p.2 = 0 → (fderiv ℝ (straighten x y) q (F q)).2 = 0) ∧
      (p.1 = 0 → (fderiv ℝ (straighten x y) q (F q)).1 = 0))
    rw [d_straighten (p := q) hX.1 hY.1]
    constructor
    · intro hp
      have hq : q.2 = y q.1 := sub_eq_zero.mp ((congrArg Prod.snd hr).trans hp)
      have hi : deriv y q.1 * (F (q.1,y q.1)).1 = (F (q.1,y q.1)).2 := hY.2
      rw [←hq,Prod.mk.eta] at hi
      exact sub_eq_zero.mpr hi.symm
    · intro hp
      have hq : q.1 = x q.2 := sub_eq_zero.mp ((congrArg Prod.fst hr).trans hp)
      have hi : deriv x q.2 * (F (x q.2,q.2)).2 = (F (x q.2,q.2)).1 := hX.2
      rw [←hq,Prod.mk.eta] at hi
      exact sub_eq_zero.mpr hi.symm
  exact ⟨C,(horizontal.eventually he).mono (fun _ hp ↦ hp.1 rfl),
    (vertical.eventually he).mono fun _ hp ↦ hp.2 rfl⟩

theorem axes_form :
    ∃ (C : Change) (u β : Point → ℝ), AnalyticAt ℝ u 0 ∧ u 0 = a ∧
      AnalyticAt ℝ β 0 ∧ β 0 = 1 ∧ ∀ᶠ p in 𝓝 (0:Point),
        C.push F p = u p • (p.1,-(b/a)*p.2*β p) := by
  obtain ⟨C,hx,hy⟩ := h.invariant_axes
  have h' := C.diagonal h
  have hd := h'.analytic.differentiableAt.hasFDerivAt
  obtain ⟨u,hu,hu₀,heu⟩ := factor_x (analyticAt_fst.comp h'.analytic) hy
  obtain ⟨v,hv,hv₀,hev⟩ := factor_y (analyticAt_snd.comp h'.analytic) hx
  have h₁ : u 0 = a := by
    change u 0 = fderiv ℝ (fun p ↦ (C.push F p).1) 0 (1,0) at hu₀
    rw [hu₀,hd.fst.fderiv]
    change (fderiv ℝ (C.push F) 0 (1,0)).1 = a
    simp [h'.linear]
  have h₂ : v 0 = -b := by
    change v 0 = fderiv ℝ (fun p ↦ (C.push F p).2) 0 (0,1) at hv₀
    rw [hv₀,hd.snd.fderiv]
    change (fderiv ℝ (C.push F) 0 (0,1)).2 = -b
    simp [h'.linear]
  let β (p : Point) := -(a/b) * (v p / u p)
  have hn : u 0 ≠ 0 := h₁.trans_ne h.apos.ne'
  have hb : AnalyticAt ℝ β 0 := analyticAt_const.mul (hv.div hu hn)
  refine ⟨C,u,β,hu,h₁,hb,?_,?_⟩
  · unfold β
    rw [h₁,h₂]
    field_simp [h.apos.ne',h.bpos.ne']
  · filter_upwards [heu,hev,hu.continuousAt.eventually_ne hn] with p hU hV hne
    apply Prod.ext
    · exact hU.trans (mul_comm _ _)
    · change (C.push F p).2 = u p * (-(b/a)*p.2*β p)
      change (C.push F p).2 = _ at hV
      rw [hV]
      unfold β
      field_simp [h.apos.ne',h.bpos.ne',hne]

end Diagonal

end Dulac.Saddle
