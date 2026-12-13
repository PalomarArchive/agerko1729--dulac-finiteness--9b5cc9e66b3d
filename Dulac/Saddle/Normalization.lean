module

public import Dulac.Saddle.Straightening
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# Orbital preparation on both separatrices

The change in the second coordinate is the product of the two
exponentials in §5.1. Its Jacobian is the identity at the origin.
-/

noncomputable section

open Set Filter Topology

namespace Dulac.Saddle
open Axis

private def stretch (k l : ℝ → ℝ) (p : Point) :=
  (p.1,p.2 * Real.exp (k p.2 + l p.1))

private lemma d_stretch {k l : ℝ → ℝ} {p : Point} (hk : AnalyticAt ℝ k p.2)
    (hl : AnalyticAt ℝ l p.1) (v : Point) :
    fderiv ℝ (stretch k l) p v =
      (v.1,Real.exp (k p.2 + l p.1) *
        (v.2 + p.2 * (deriv k p.2 * v.2 + deriv l p.1 * v.1))) := by
  have h₁ := (hasFDerivAt_id (𝕜 := ℝ) p).fst
  have h₂ := (hasFDerivAt_id (𝕜 := ℝ) p).snd
  have hd := (h₁.prodMk (h₂.mul ((hk.differentiableAt.hasDerivAt.comp_hasFDerivAt p h₂).add
    (hl.differentiableAt.hasDerivAt.comp_hasFDerivAt p h₁)).exp)).fderiv
  have he := congrArg (fun f : Point →L[ℝ] Point ↦ f v) hd
  simp at he
  change fderiv ℝ (stretch k l) p v = _ at he
  rw [he]
  congr 1
  ring

/-- Normalize the coefficient on the two axes simultaneously. -/
theorem normalize_axes {β : Point → ℝ} (hb : AnalyticAt ℝ β 0) (hb₀ : β 0 = 1) (ρ : ℝ) :
    ∃ (D : Change) (g : Point → ℝ), AnalyticAt ℝ g 0 ∧
      (∀ p, (D.f p).1 = p.1 ∧ (0 < (D.f p).2 ↔ 0 < p.2)) ∧
      ∀ᶠ p in 𝓝 (0:Point),
        fderiv ℝ D.f (D.g p) ((D.g p).1,-ρ*(D.g p).2*β (D.g p)) =
          (p.1,-ρ*p.2*(1+p.1*p.2*g p)) := by
  let A (x : ℝ) := β (x,0)
  let B (y : ℝ) := β (0,y)
  have ha : AnalyticAt ℝ A 0 := hb.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hc : AnalyticAt ℝ B 0 := hb.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have ha₀ : A 0 = 1 := hb₀
  have hc₀ : B 0 = 1 := hb₀
  have hn : B 0 ≠ 0 := hc₀.trans_ne one_ne_zero
  obtain ⟨k,hk,hk₀,dk⟩ := log_primitive (hc.inv hn)
  obtain ⟨l,hl,hl₀,dl⟩ := log_primitive
    (show AnalyticAt ℝ (fun x ↦ ρ * A x) 0 from analyticAt_const.mul ha)
  have ht : AnalyticAt ℝ (stretch k l) 0 :=
    analyticAt_fst.prod (analyticAt_snd.mul
      ((hk.comp_of_eq analyticAt_snd rfl).add (hl.comp_of_eq analyticAt_fst rfl)).rexp')
  have ht₀ : stretch k l 0 = 0 := by simp [stretch]
  have hd : HasFDerivAt (stretch k l) (.id ℝ Point) 0 := by
    have hh : fderiv ℝ (stretch k l) 0 = .id ℝ Point := by
      apply ContinuousLinearMap.ext
      intro v
      rw [d_stretch (p := 0) hk hl]
      simp [hk₀,hl₀]
    rw [←hh]; exact ht.differentiableAt.hasFDerivAt
  let D := Change.ofTangent _ ht ht₀ hd
  let e (q : Point) := β q * (B q.2)⁻¹ - A q.1
  have he : AnalyticAt ℝ e 0 :=
    (hb.mul ((hc.inv hn).comp_of_eq analyticAt_snd rfl)).sub
      (ha.comp_of_eq analyticAt_fst rfl)
  have hex : ∀ᶠ x in 𝓝 (0:ℝ), e (x,0) = 0 :=
    Eventually.of_forall fun x ↦ by simp [e,hc₀,A]
  have hey : ∀ᶠ y in 𝓝 (0:ℝ), e (0,y) = 0 := by
    filter_upwards [hc.continuousAt.eventually_ne hn] with y hy
    change B y * (B y)⁻¹ - A 0 = 0
    rw [mul_inv_cancel₀ hy,ha₀,sub_self]
  obtain ⟨r,hr,her⟩ := factor_xy he hex hey
  let u (q : Point) := r q / Real.exp (k q.2 + l q.1)
  have hu : AnalyticAt ℝ u 0 :=
    hr.div ((hk.comp_of_eq analyticAt_snd rfl).add
      (hl.comp_of_eq analyticAt_fst rfl)).rexp' (Real.exp_ne_zero _)
  refine ⟨D,u ∘ D.g,hu.comp_of_eq D.analytic_inv D.zero_inv,?_,?_⟩
  · intro p
    exact ⟨rfl,mul_pos_iff_of_pos_right (Real.exp_pos _)⟩
  have heq : ∀ᶠ q in 𝓝 (0:Point),
      fderiv ℝ (stretch k l) q (q.1,-ρ*q.2*β q) =
        ((stretch k l q).1,-ρ*(stretch k l q).2*
          (1+(stretch k l q).1*(stretch k l q).2*u q)) := by
    filter_upwards [snd_zero.eventually (hk.eventually_analyticAt.and dk),
      fst_zero.eventually (hl.eventually_analyticAt.and dl),her] with q hK hL hR
    rw [d_stretch hK.1 hL.1]
    have hs : (stretch k l q).1 * (stretch k l q).2 * u q = e q := by
      rw [hR]
      unfold stretch u
      dsimp only
      field_simp
    rw [hs]
    have dk' : q.2 * deriv k q.2 = (B q.2)⁻¹ - (B 0)⁻¹ := hK.2
    have dl' : q.1 * deriv l q.1 = ρ * A q.1 - ρ * A 0 := hL.2
    rw [hc₀,inv_one] at dk'
    rw [ha₀,mul_one] at dl'
    unfold stretch e
    dsimp only
    congr 1
    linear_combination q.2 * Real.exp (k q.2 + l q.1) * (dl' - ρ * β q * dk')
  filter_upwards [D.right,D.tendsto_inv.eventually heq] with p hp he'
  change stretch k l (D.g p) = p at hp
  rw [hp] at he'
  exact he'

/-- Analytic saddle preparation in eigenvector coordinates, including the
positive time factor and a proof that the error is divisible by both coordinates. -/
theorem Diagonal.prepare {F : Point → Point} {a b : ℝ} (h : Diagonal F a b) :
    ∃ (C : Change) (u g : Point → ℝ), AnalyticAt ℝ u 0 ∧ u 0 = a ∧ AnalyticAt ℝ g 0 ∧
      ∀ᶠ p in 𝓝 (0:Point), 0 < u p ∧
        C.push F p = u p • (p.1,-(b/a)*p.2*(1+p.1*p.2*g p)) := by
  obtain ⟨C,u,β,hu,hu₀,hb,hb₀,he⟩ := h.axes_form
  obtain ⟨D,g,hg,_,hd⟩ := normalize_axes hb hb₀ (b/a)
  have hp : ∀ᶠ p in 𝓝 0, 0 < u p :=
    continuousAt_const.eventually_lt hu.continuousAt (h.apos.trans_eq hu₀.symm)
  refine ⟨C.thenDo D,u ∘ D.g,g,hu.comp_of_eq D.analytic_inv D.zero_inv,
    by simp [D.zero_inv,hu₀],hg,?_⟩
  filter_upwards [D.tendsto_inv.eventually hp,D.tendsto_inv.eventually he,hd,
    C.push_thenDo D F] with p hp' he' hd' hh
  refine ⟨hp',?_⟩
  change (C.thenDo D).push F p = fderiv ℝ D.f (D.g p) (C.push F (D.g p)) at hh
  rw [hh,he',map_smul,hd']
  rfl

end Dulac.Saddle
