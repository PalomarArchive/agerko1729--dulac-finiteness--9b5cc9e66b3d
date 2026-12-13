module

public import Dulac.Saddle.Briot
public import Dulac.Surface.Difference

@[expose] public section

/-!
# Analytic invariant graphs of a planar saddle

We use eigenvector coordinates centred at the zero. Dividing the field
on the lines `y = x v` gives a regular singular equation for the slope.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Dulac.Saddle
open Axis

structure Diagonal (F : Point → Point) (a b : ℝ) : Prop where
  analytic : AnalyticAt ℝ F 0
  zero : F 0 = 0
  linear : ∀ p, fderiv ℝ F 0 p = (a*p.1,-b*p.2)
  apos : 0 < a
  bpos : 0 < b

namespace Diagonal

variable {F : Point → Point} {a b : ℝ} (h : Diagonal F a b)
include h

theorem blowup :
    ∃ G : Point → Point, AnalyticAt ℝ G 0 ∧ (∀ u, G (0,u) = (a,-b*u)) ∧
      ∀ᶠ p in 𝓝 (0:Point), F (p.1,p.1*p.2) = p.1 • G p := by
  obtain ⟨g,hg,hg₀,he⟩ := analytic_difference h.analytic
  let A (p : Point) := (p.1,p.1*p.2)
  have hA : AnalyticAt ℝ A 0 := analyticAt_fst.prod (analyticAt_fst.mul analyticAt_snd)
  have hA₀ : A 0 = 0 := by simp [A]
  have ht : Tendsto A (𝓝 0) (𝓝 0) := by simpa only [hA₀] using hA.continuousAt.tendsto
  let G (p : Point) := g (A p) (1,p.2)
  have hG : AnalyticAt ℝ G 0 := by
    have hh : ContDiffAt ℝ ω (g ∘ A) 0 := (hg.comp_of_eq hA hA₀).contDiffAt
    exact (hh.clm_apply (show ContDiffAt ℝ ω (fun p : Point ↦ ((1:ℝ),p.2)) 0 by
      fun_prop)).analyticAt
  refine ⟨G,hG,?_,?_⟩
  · intro u
    have hx : A (0,u) = 0 := by simp [A]
    simp [G,hx,hg₀,h.linear]
  · filter_upwards [ht.eventually he] with p hp
    simp only [h.zero,sub_zero] at hp
    change F (A p) = p.1 • g (A p) (1,p.2)
    rw [hp,←map_smul]
    congr 1
    simp [A]

theorem unstable :
    ∃ y : ℝ → ℝ, AnalyticAt ℝ y 0 ∧ y 0 = 0 ∧ deriv y 0 = 0 ∧
      ∀ᶠ x in 𝓝 0, deriv y x * (F (x,y x)).1 = (F (x,y x)).2 := by
  obtain ⟨G,hG,he,hF⟩ := h.blowup
  have h₁ : AnalyticAt ℝ (fun p ↦ (G p).1) 0 := analyticAt_fst.comp hG
  have h₂ : AnalyticAt ℝ (fun p ↦ (G p).2) 0 := analyticAt_snd.comp hG
  have h₀ : (G 0).1 ≠ 0 := by
    change (G (0,0)).1 ≠ 0
    rw [he]
    exact h.apos.ne'
  let H (p : Point) := (G p).2 / (G p).1 + (b/a) * p.2
  have hH : AnalyticAt ℝ H 0 := (h₂.div h₁ h₀).add (analyticAt_const.mul analyticAt_snd)
  have hHe : ∀ᶠ u in 𝓝 (0:ℝ), H (0,u) = 0 := Eventually.of_forall fun u ↦ by
    unfold H
    rw [he]
    dsimp
    ring
  have hγ : 0 ≤ 1 + b/a := (add_pos zero_lt_one (div_pos h.bpos h.apos)).le
  obtain ⟨z,hz₀,hz,hze⟩ := Briot.solve_axis hγ hH hHe
  let y (x : ℝ) := x * z x
  have hd {x : ℝ} (hx : AnalyticAt ℝ z x) : deriv y x = z x + x * deriv z x := by
    have hh := ((hasDerivAt_id x).mul hx.differentiableAt.hasDerivAt).deriv
    simp only [id_eq,one_mul] at hh
    exact hh
  have ht : Tendsto (fun x ↦ (x,z x)) (𝓝 0) (𝓝 (0:Point)) :=
    tendsto_id.prodMk_nhds (by simpa only [hz₀] using hz.continuousAt.tendsto)
  refine ⟨y,analyticAt_id.mul hz,by simp [y],by simp [hd hz,hz₀],?_⟩
  filter_upwards [hz.eventually_analyticAt,hze,ht.eventually hF,
    ht.eventually (h₁.continuousAt.eventually_ne h₀)] with x hx he' hf hn
  have hh : deriv y x = (G (x,z x)).2 / (G (x,z x)).1 := by
    rw [hd hx]
    change x * deriv z x + (1+b/a)*z x =
      (G (x,z x)).2 / (G (x,z x)).1 + (b/a) * z x at he'
    linear_combination he'
  change F (x,y x) = x • G (x,z x) at hf
  rw [hf]
  change deriv y x * (x*(G (x,z x)).1) = x*(G (x,z x)).2
  rw [mul_left_comm,(eq_div_iff hn).mp hh]

def reverse (F : Point → Point) (p : Point) := -(F p.swap).swap

theorem reversed : Diagonal (reverse F) b a := by
  let s := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap
  have he : reverse F = fun p ↦ -(s (F (s p))) := rfl
  have hs : s 0 = 0 := s.map_zero
  have h₁ : AnalyticAt ℝ (F ∘ s) 0 := h.analytic.comp_of_eq (s.analyticAt 0) hs
  rw [he]
  refine ⟨((s.analyticAt _).comp h₁).neg,by simp [h.zero],?_,h.bpos,h.apos⟩
  intro p
  have hd : HasFDerivAt (F ∘ s) (fderiv ℝ F 0 ∘L s) 0 :=
    (show HasFDerivAt F (fderiv ℝ F 0) (s 0) by rw [hs]; exact
      h.analytic.differentiableAt.hasFDerivAt).comp 0 s.hasFDerivAt
  have hh := (s.hasFDerivAt.comp 0 hd).neg.fderiv
  change fderiv ℝ (-(s ∘ F ∘ s)) 0 p = _
  rw [hh]
  change -(fderiv ℝ F 0 p.swap).swap = _
  rw [h.linear]
  ext <;> simp

theorem stable :
    ∃ x : ℝ → ℝ, AnalyticAt ℝ x 0 ∧ x 0 = 0 ∧ deriv x 0 = 0 ∧
      ∀ᶠ y in 𝓝 0, deriv x y * (F (x y,y)).2 = (F (x y,y)).1 := by
  obtain ⟨x,hx,h₀,hd,hf⟩ := h.reversed.unstable
  refine ⟨x,hx,h₀,hd,?_⟩
  filter_upwards [hf] with y hy
  change deriv x y * -(F (x y,y)).2 = -(F (x y,y)).1 at hy
  simpa only [mul_neg,neg_inj] using hy

end Diagonal

end Dulac.Saddle
