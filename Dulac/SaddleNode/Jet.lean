module

public import Dulac.SaddleNode.Raise
public import Dulac.SaddleNode.FiniteOrder

@[expose] public section

/-! # The weak rank and linearization on the strong axis -/

open Filter Set Function Dulac.Saddle Dulac.Saddle.Axis
open scoped Topology ContDiff

noncomputable section
namespace Dulac.SaddleNode

variable {F : Point → Point} {l : ℝ}

theorem Semi.rank (h : Semi F l) : ∃ k : ℕ, 0 < k ∧ ∃ o : Order F (k+1), o.W 0 ≠ 0 := by
  by_contra! H
  have all (j : ℕ) : Nonempty (Order F (j+2)) := by
    induction j with
    | zero =>
      obtain ⟨o,he⟩ := h.initial
      exact Order.raise (k := 0) h o he
    | succ j ih =>
      obtain ⟨o⟩ := ih
      exact Order.raise (k := j+1) h o (H _ (by omega) o)
  obtain ⟨s,hn⟩ := h.bound
  exact hn (all s)

/-- The strong component has been made linear in the fiber through order j. -/
structure Jet (F : Point → Point) (k j : ℕ) where
  C : Change
  w : Point → ℝ
  wa : AnalyticAt ℝ w 0
  nz : w 0 ≠ 0
  P : Polynomial ℝ
  deg : P.natDegree ≤ j
  eigen : P.eval 0 ≠ 0
  B : Point → ℝ
  ba : AnalyticAt ℝ B 0
  eqn : ∀ᶠ p in 𝓝 0, C.push F p =
    w p • (p.1^(k+1), P.eval p.1 * p.2 + p.1^(j+1)*B p)

lemma Jet.transfer {k j : ℕ} (C D : Change) (w : Point → ℝ) (hw : AnalyticAt ℝ w 0)
    (hn : w 0 ≠ 0) (P : Polynomial ℝ) (hp : P.natDegree ≤ j) (he : P.eval 0 ≠ 0)
    (B : Point → ℝ) (hb : AnalyticAt ℝ B 0)
    (eqn : ∀ᶠ p in 𝓝 0, fderiv ℝ D.f p (C.push F p) = w p •
      ((D.f p).1^(k+1), P.eval (D.f p).1 * (D.f p).2 + (D.f p).1^(j+1)*B p)) :
    Nonempty (Jet F k j) := by
  refine ⟨⟨C.thenDo D,w ∘ D.g,hw.comp_of_eq D.analytic_inv D.zero_inv,
    by simpa [D.zero_inv],P,hp,he,B ∘ D.g,hb.comp_of_eq D.analytic_inv D.zero_inv,?_⟩⟩
  filter_upwards [D.tendsto_inv.eventually eqn,D.right,C.push_thenDo D F] with p hi hr hC
  rw [hC]
  rwa [hr] at hi

lemma linearize {H : ℝ → ℝ} (ha : AnalyticAt ℝ H 0) (hn : H 0 ≠ 0) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧ deriv g 0 = 1 ∧
      ∀ᶠ t in 𝓝 0, deriv g t * (t * H t) = H 0 * g t := by
  obtain ⟨u,hu,hu₀,hue⟩ := log_primitive
    (show AnalyticAt ℝ (fun t => H 0 / H t) 0 from analyticAt_const.div ha hn)
  let g (t : ℝ) := t * Real.exp (u t)
  have hd {t : ℝ} (h : AnalyticAt ℝ u t) :
      deriv g t = Real.exp (u t) * (1 + t * deriv u t) := by
    have he := ((hasDerivAt_id t).fun_mul h.differentiableAt.hasDerivAt.exp).deriv
    change deriv g t = _ at he
    rw [he]
    dsimp
    ring
  refine ⟨g,analyticAt_id.mul hu.rexp',by simp [g],by simp [hd hu,hu₀],?_⟩
  filter_upwards [hue,hu.eventually_analyticAt,ha.continuousAt.eventually_ne hn] with t he ht hh
  rw [hd ht,he,div_self hn]
  unfold g
  field_simp
  ring

theorem Order.jet (h : Semi F l) {k : ℕ} (o : Order F (k+1)) (hn : o.W 0 ≠ 0) :
    Nonempty (Jet F k 0) := by
  have hy := h.change o.C
  obtain ⟨Q,hQ,h₀,hQe⟩ := hy.axis
  let H (y : ℝ) := Q y / o.W (0,y)
  have ha : AnalyticAt ℝ H 0 := hQ.div
    (o.analytic.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl) hn
  have hl : H 0 ≠ 0 := div_ne_zero (h₀.trans_ne h.nz) hn
  obtain ⟨g,hg,hg₀,hg',he⟩ := linearize ha hl
  let f (p : Point) := (p.1,g p.2)
  have hf : AnalyticAt ℝ f 0 := analyticAt_fst.prod (hg.comp_of_eq analyticAt_snd rfl)
  have hd {p : Point} (hh : AnalyticAt ℝ g p.2) (v : Point) :
      fderiv ℝ f p v = (v.1,deriv g p.2 * v.2) := by
    have hid := hasFDerivAt_id (𝕜 := ℝ) p
    have hi := (hid.fst.prodMk (hh.differentiableAt.hasDerivAt.comp_hasFDerivAt p hid.snd)).fderiv
    have hv := congrArg (fun L : Point →L[ℝ] Point => L v) hi
    simp at hv
    exact hv
  have hid : fderiv ℝ f 0 = .id ℝ Point := by
    apply ContinuousLinearMap.ext
    intro v
    rw [hd (p := 0) hg]
    simp [hg']
  let D := Change.ofTangent _ hf (by simp [f,hg₀]) (hid ▸ hf.differentiableAt.hasFDerivAt)
  let R (p : Point) := deriv g p.2 * ((o.C.push F p).2 / o.W p) - H 0 * g p.2
  have hR : AnalyticAt ℝ R 0 := ((hg.deriv.comp_of_eq analyticAt_snd rfl).mul
    ((analyticAt_snd.comp hy.analytic).div o.analytic hn)).sub
      (analyticAt_const.mul (hg.comp_of_eq analyticAt_snd rfl))
  have haxis : ∀ᶠ t in 𝓝 (0:ℝ), R (0,t) = 0 := by
    filter_upwards [he,hQe] with t ht he
    simp only [R,he,mul_div_assoc]
    exact sub_eq_zero.mpr ht
  obtain ⟨B,hB,_,heB⟩ := factor_x hR haxis
  refine Jet.transfer o.C D o.W o.analytic hn (Polynomial.C (H 0)) (by simp) (by simpa) B hB ?_
  filter_upwards [o.eqn,heB,o.analytic.continuousAt.eventually_ne hn,
    snd_zero.eventually hg.eventually_analyticAt] with p ho hb hn hh
  change fderiv ℝ f p _ = _ • (p.1^_, _ + p.1^_*_)
  rw [hd hh,Polynomial.eval_C]
  apply Prod.ext
  · exact ho.trans (mul_comm _ _)
  · change deriv g p.2 * _ = o.W p * (H 0 * g p.2 + p.1^(0+1)*B p)
    rw [zero_add,pow_one,←hb]
    unfold R
    field_simp
    ring

end Dulac.SaddleNode
