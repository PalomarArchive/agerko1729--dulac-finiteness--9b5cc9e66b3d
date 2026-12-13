module

public import Dulac.Saddle.Separatrices

@[expose] public section

/-! # Analytic changes of coordinates tangent to the identity -/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Dulac.Saddle
open Axis

structure Change where
  f : Point → Point
  g : Point → Point
  analytic : AnalyticAt ℝ f 0
  analytic_inv : AnalyticAt ℝ g 0
  zero : f 0 = 0
  zero_inv : g 0 = 0
  hd : HasFDerivAt f (.id ℝ Point) 0
  hd_inv : HasFDerivAt g (.id ℝ Point) 0
  left : ∀ᶠ p in 𝓝 0, g (f p) = p
  right : ∀ᶠ p in 𝓝 0, f (g p) = p

namespace Change

def ofTangent (f : Point → Point) (hf : AnalyticAt ℝ f 0) (h₀ : f 0 = 0)
    (hd : HasFDerivAt f (.id ℝ Point) 0) : Change := by
  let e := ContinuousLinearEquiv.refl ℝ Point
  have he : HasFDerivAt f (e : Point →L[ℝ] Point) 0 := hd
  have hc : ContDiffAt ℝ ω f 0 := hf.contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hc.hasStrictFDerivAt' he hn
  let g := hc.localInverse he hn
  have hg : AnalyticAt ℝ g (f 0) := (hc.to_localInverse he hn).analyticAt
  have hg₀ : g (f 0) = 0 := hc.localInverse_apply_image he hn
  have hgd : HasFDerivAt g (.id ℝ Point) (f 0) := hs.to_localInverse.hasFDerivAt
  have hr : ∀ᶠ p in 𝓝 (f 0), f (g p) = p := hs.eventually_right_inverse
  rw [h₀] at hg hg₀ hgd hr
  exact ⟨f,g,hf,hg,h₀,hg₀,hd,hgd,hs.eventually_left_inverse,hr⟩

variable (C : Change)

lemma tendsto : Tendsto C.f (𝓝 0) (𝓝 0) := by
  simpa only [C.zero] using C.analytic.continuousAt.tendsto

lemma tendsto_inv : Tendsto C.g (𝓝 0) (𝓝 0) := by
  simpa only [C.zero_inv] using C.analytic_inv.continuousAt.tendsto

def thenDo (D : Change) : Change where
  f := D.f ∘ C.f
  g := C.g ∘ D.g
  analytic := D.analytic.comp_of_eq C.analytic C.zero
  analytic_inv := C.analytic_inv.comp_of_eq D.analytic_inv D.zero_inv
  zero := by simp [C.zero,D.zero]
  zero_inv := by simp [D.zero_inv,C.zero_inv]
  hd := by
    have h : HasFDerivAt D.f (.id ℝ Point) (C.f 0) := by rw [C.zero]; exact D.hd
    exact h.comp 0 C.hd
  hd_inv := by
    have h : HasFDerivAt C.g (.id ℝ Point) (D.g 0) := by rw [D.zero_inv]; exact C.hd_inv
    exact h.comp 0 D.hd_inv
  left := by
    filter_upwards [C.left,C.tendsto.eventually D.left] with p hp he
    simp only [Function.comp_apply,he,hp]
  right := by
    filter_upwards [D.right,D.tendsto_inv.eventually C.right] with p hp he
    simp only [Function.comp_apply,he,hp]

def push (F : Point → Point) (p : Point) := fderiv ℝ C.f (C.g p) (F (C.g p))

lemma push_eq (F : Point → Point) :
    ∀ᶠ p in 𝓝 0, fderiv ℝ C.f p (F p) = C.push F (C.f p) := by
  filter_upwards [C.left] with p hp
  rw [push,hp]

lemma unpush_eq (F : Point → Point) :
    ∀ᶠ p in 𝓝 0, fderiv ℝ C.g p (C.push F p) = F (C.g p) := by
  have h : C.g ∘ C.f =ᶠ[𝓝 0] id := C.left
  have hi : ∀ᶠ q in 𝓝 0, fderiv ℝ (C.g ∘ C.f) q = .id ℝ Point := by
    filter_upwards [h.eventuallyEq_nhds] with q hq
    rw [hq.fderiv_eq,fderiv_id]
  filter_upwards [C.tendsto_inv.eventually hi,C.right,C.analytic_inv.eventually_analyticAt,
    C.tendsto_inv.eventually C.analytic.eventually_analyticAt] with p hp hr hg hf
  rw [fderiv_comp _ (by rw [hr]; exact hg.differentiableAt) hf.differentiableAt,hr] at hp
  exact congrArg (fun l : Point →L[ℝ] Point ↦ l (F (C.g p))) hp

lemma diagonal {F : Point → Point} {a b : ℝ} (h : Diagonal F a b) :
    Diagonal (C.push F) a b := by
  let H (p : Point) := fderiv ℝ C.f p (F p)
  have ha : AnalyticAt ℝ H 0 :=
    ((C.analytic.fderiv.contDiffAt (n := ω)).clm_apply h.analytic.contDiffAt).analyticAt
  have hd : fderiv ℝ H 0 = fderiv ℝ F 0 := by
    have hi := (C.analytic.fderiv.differentiableAt.hasFDerivAt.clm_apply
      h.analytic.differentiableAt.hasFDerivAt).fderiv
    unfold H
    rw [hi,C.hd.fderiv,h.zero]
    simp
  refine ⟨ha.comp_of_eq C.analytic_inv C.zero_inv,by simp [push,C.zero_inv,h.zero],
    ?_,h.apos,h.bpos⟩
  intro p
  change fderiv ℝ (H ∘ C.g) 0 p = _
  rw [fderiv_comp _ (by rw [C.zero_inv]; exact ha.differentiableAt)
    C.hd_inv.differentiableAt,C.zero_inv,hd,C.hd_inv.fderiv]
  exact h.linear p

lemma push_thenDo (D : Change) (F : Point → Point) :
    (C.thenDo D).push F =ᶠ[𝓝 0] D.push (C.push F) := by
  have hh : ∀ᶠ q in 𝓝 0, fderiv ℝ (D.f ∘ C.f) (C.g q) =
      fderiv ℝ D.f q ∘L fderiv ℝ C.f (C.g q) := by
    filter_upwards [C.right,C.tendsto_inv.eventually C.analytic.eventually_analyticAt,
      D.analytic.eventually_analyticAt] with p hr hc hd
    rw [fderiv_comp _ (by rw [hr]; exact hd.differentiableAt) hc.differentiableAt,hr]
  filter_upwards [D.tendsto_inv.eventually hh] with p hp
  exact congrArg (fun l : Point →L[ℝ] Point ↦ l (F (C.g (D.g p)))) hp

end Change

end Dulac.Saddle
