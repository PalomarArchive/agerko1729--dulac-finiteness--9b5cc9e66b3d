module

public import Dulac.Saddle.DulacMonomials

@[expose] public section

/-! # How a triangular change of variables modifies the two remaining edges -/

noncomputable section

open Set Filter Topology

namespace Dulac.Saddle.Finite
open Axis

def slope (ρ : ℝ) (P : Point → ℝ) (m n : ℕ) (r : Point → ℝ) (z : Point) :=
  -ρ + P z + term m n z * r z

/-- An intermediate stage of the preparation, expressed in the
original axes. New charts preserve the first coordinate and the signs
of the second coordinate. -/
structure Block (F : Point → Point) (ρ : ℝ) (P : Point → ℝ) (m n : ℕ) where
  mp : 0 < m
  np : 0 < n
  terms : Terms P
  C : Change
  same : ∀ᶠ z in 𝓝 0, (C.f z).1 = z.1 ∧ (0 < (C.f z).2 ↔ 0 < z.2)
  u : Point → ℝ
  r : Point → ℝ
  hu : AnalyticAt ℝ u 0
  hr : AnalyticAt ℝ r 0
  pos : 0 < u 0
  eqn : ∀ᶠ z in 𝓝 0, C.push F z = u z • velocity (slope ρ P m n r) z

private lemma d_scale {u : Point → ℝ} {p : Point} (hu : AnalyticAt ℝ u p) (v : Point) :
    fderiv ℝ (scaleY u) p v = (v.1,p.2 * fderiv ℝ u p v + u p * v.2) := by
  have hi := hasFDerivAt_id (𝕜 := ℝ) p
  have hd := (hi.fst.prodMk (hi.snd.mul hu.differentiableAt.hasFDerivAt)).fderiv
  exact congrArg (fun f : Point →L[ℝ] Point ↦ f v) hd

private def scaling (u : Point → ℝ) (hu : AnalyticAt ℝ u 0) (h₀ : u 0 = 1) : Change := by
  have ha : AnalyticAt ℝ (scaleY u) 0 := analyticAt_fst.prod (analyticAt_snd.mul hu)
  have hd : fderiv ℝ (scaleY u) 0 = .id ℝ Point := by
    apply ContinuousLinearMap.ext
    intro v; simp [d_scale hu,h₀]
  exact Change.ofTangent _ ha (by simp [scaleY]) (hd ▸ ha.differentiableAt.hasFDerivAt)

namespace Block
variable {F : Point → Point} {ρ : ℝ} {P : Point → ℝ} {m n : ℕ} (B : Block F ρ P m n)

abbrev β := slope ρ P m n B.r

lemma analytic_slope : AnalyticAt ℝ B.β 0 :=
  (analyticAt_const.add B.terms.analytic).add ((analytic_term _ _ _).mul B.hr)

lemma slope_x_zero (y : ℝ) : B.β (0,y) = -ρ := by
  simp [β,slope,B.terms.x_zero,term_x_zero B.mp]

lemma slope_y_zero (x : ℝ) : B.β (x,0) = -ρ := by
  simp [β,slope,B.terms.y_zero,term_y_zero _ B.np]

/-- Retain a multiple of the corner monomial. -/
def retain (c : ℝ) : Block F ρ (fun z ↦ P z + c * term m n z) m n where
  mp := B.mp
  np := B.np
  terms := B.terms.cons B.mp B.np c
  C := B.C
  same := B.same
  u := B.u
  r := fun z ↦ B.r z - c
  hu := B.hu
  hr := B.hr.sub analyticAt_const
  pos := B.pos
  eqn := by
    have he : slope ρ (fun z ↦ P z + c * term m n z) m n (fun z ↦ B.r z - c) = B.β := by
      funext z; unfold β slope; dsimp only; ring
    rw [he]; exact B.eqn

/-- Preserve the corner and the retained terms. The new coefficient on
either axis is the old one plus the homological operator applied to g. -/
lemma change {g : Point → ℝ} (hg : AnalyticAt ℝ g 0) :
    ∃ B' : Block F ρ P m n,
      ∀ᶠ z in 𝓝 (0:Point), z.1 = 0 ∨ z.2 = 0 →
        B'.r z = B.r z + (m - n*ρ)*g z + act B.β g z := by
  let s := term m n
  let u (z : Point) := 1+s z*g z
  have hu : AnalyticAt ℝ u 0 := analyticAt_const.add ((analytic_term _ _ _).mul hg)
  have hu₀ : u 0 = 1 := by
    change 1+term m n (0,0)*g 0 = 1
    rw [term_x_zero B.mp,zero_mul,add_zero]
  have hp : ∀ᶠ z in 𝓝 (0:Point), 0 < u z :=
    continuousAt_const.eventually_lt hu.continuousAt (by rw [hu₀]; norm_num)
  let D := scaling u hu hu₀
  obtain ⟨K,hK,hx,hy,hP⟩ := B.terms.difference hu hg (s := s) (fun _ ↦ rfl)
  let L (z : Point) := (m+n*B.β z)*g z + act B.β g z
  have hL : AnalyticAt ℝ L 0 :=
    ((analyticAt_const.add (analyticAt_const.mul B.analytic_slope)).mul hg).add
      (analytic_act B.analytic_slope hg)
  let H (z : Point) := (B.r z - K z + L z / u z) / u z^n
  have hH : AnalyticAt ℝ H 0 :=
    ((B.hr.sub hK).add (hL.div hu (by rw [hu₀]; exact one_ne_zero))).div
      (hu.pow n) (by simp [hu₀])
  have he : ∀ᶠ z in 𝓝 0, fderiv ℝ D.f z (velocity B.β z) =
      velocity (slope ρ P m n (H ∘ D.g)) (D.f z) := by
    filter_upwards [hu.eventually_analyticAt,hg.eventually_analyticAt,hp,D.left] with z ha hb hz hd
    have hd' : act B.β u z = s z * L z := by
      have hi : act B.β u z = act B.β (fun t ↦ s t*g t) z := by
        unfold act u
        rw [fderiv_const_add]
      rw [hi,act_mul B.β (show AnalyticAt ℝ s z from analytic_term _ _ _) hb]
      unfold s L
      rw [act_term]
      ring
    change fderiv ℝ (scaleY u) z (velocity B.β z) =
      velocity (slope ρ P m n (H ∘ D.g)) (scaleY u z)
    rw [d_scale ha]
    change D.g (scaleY u z) = z at hd
    apply Prod.ext
    · rfl
    · change z.2 * act B.β u z + u z * (z.2*B.β z) =
        (z.2*u z) * (-ρ + P (scaleY u z) + term m n (scaleY u z)*H (D.g (scaleY u z)))
      rw [hd',hd,hP,term_scale]
      change z.2 * (s z*L z) + u z * (z.2*(-ρ+P z+s z*B.r z)) =
        (z.2*u z) * (-ρ+(P z+s z*K z)+s z*u z^n*H z)
      unfold H
      field_simp
      ring
  let B' : Block F ρ P m n := {
    mp := B.mp, np := B.np, terms := B.terms, C := B.C.thenDo D
    same := by
      filter_upwards [B.same,B.C.tendsto.eventually hp] with z ha hb
      exact ⟨ha.1,(mul_pos_iff_of_pos_right hb).trans ha.2⟩
    u := B.u ∘ D.g, r := H ∘ D.g
    hu := B.hu.comp_of_eq D.analytic_inv D.zero_inv
    hr := hH.comp_of_eq D.analytic_inv D.zero_inv
    pos := by simpa only [Function.comp_apply,D.zero_inv] using B.pos
    eqn := by
      filter_upwards [B.C.push_thenDo D F,D.tendsto_inv.eventually B.eqn,
        D.tendsto_inv.eventually he,D.right] with z h₁ h₂ h₃ h₄
      change _ = fderiv ℝ D.f (D.g z) (B.C.push F (D.g z)) at h₁
      change B.C.push F (D.g z) = B.u (D.g z) • velocity B.β (D.g z) at h₂
      rw [h₁,h₂,map_smul,h₃,h₄]
      rfl }
  refine ⟨B',?_⟩
  filter_upwards [D.left] with z hd hz
  have hh : s z = 0 ∧ B.β z = -ρ ∧ K z = 0 := by
    rcases z with ⟨x,y⟩
    rcases hz with hz | hz
    · change x = 0 at hz
      subst x
      exact ⟨term_x_zero B.mp _ _,B.slope_x_zero _,hx _⟩
    · change y = 0 at hz
      subst y
      exact ⟨term_y_zero _ B.np _,B.slope_y_zero _,hy _⟩
  have hu' : u z = 1 := by simp [u,hh.1]
  have hf : D.f z = z := by change scaleY u z = z; simp [scaleY,hu']
  rw [hf] at hd
  change H (D.g z) = _
  rw [hd]
  unfold H L
  rw [hu',hh.2.1,hh.2.2,one_pow,div_one,div_one]
  ring

end Block

end Dulac.Saddle.Finite
