module

public import Dulac.Algebra.Basic
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section

/-!
# Identity on a translate of the real plane

Identity theorem used in Theorem 4.6 and Definition 4.16. The local step
complexifies the real lines `x + t y` through nearby real points and evaluates
their analytic continuations at `t = i`.
-/

open Filter Topology

namespace Dulac.Algebra

abbrev CPoint (n : ℕ) := Fin n → ℂ

variable {n : ℕ}

def ofR (x : Point n) : CPoint n := fun i => x i

def re (z : CPoint n) : Point n := fun i => (z i).re

def im (z : CPoint n) : Point n := fun i => (z i).im

@[simp] theorem ofR_zero : ofR (0 : Point n) = 0 := rfl
@[simp] theorem re_zero : re (0 : CPoint n) = 0 := rfl
@[simp] theorem im_zero : im (0 : CPoint n) = 0 := rfl

theorem ofR_add (x y : Point n) : ofR (x + y) = ofR x + ofR y := by
  ext i
  simp [ofR]

theorem ofR_smul (x : Point n) (t : ℝ) : ofR (t • x) = (t : ℂ) • ofR x := by
  ext i
  simp [ofR]

theorem ofR_re_add_I_smul (z : CPoint n) : ofR (re z) + Complex.I • ofR (im z) = z := by
  funext i
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, re, im, ofR, mul_comm Complex.I]
    using Complex.re_add_im (z i)

@[fun_prop] theorem continuous_ofR : Continuous (ofR : Point n → CPoint n) := by
  unfold ofR
  fun_prop

@[fun_prop] theorem continuous_re : Continuous (re : CPoint n → Point n) := by
  unfold re
  fun_prop

@[fun_prop] theorem continuous_im : Continuous (im : CPoint n → Point n) := by
  unfold im
  fun_prop

private theorem tendsto_punctured_ofReal :
    Tendsto Complex.ofReal (𝓝[>] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨Complex.continuous_ofReal.continuousAt.continuousWithinAt, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt hx)

/-- Local identity across a totally real affine subspace. -/
theorem eventuallyEq_zero_of_real_aux {f : CPoint n → ℂ} {z₀ : CPoint n}
    (hf : ∀ᶠ z in 𝓝 z₀, ∀ (γ : ℂ → CPoint n) (t : ℂ),
      AnalyticAt ℂ γ t → γ t = z → AnalyticAt ℂ (f ∘ γ) t)
    (h : ∀ᶠ x : Point n in 𝓝 0, f (z₀ + ofR x) = 0) :
    f =ᶠ[𝓝 z₀] 0 := by
  let L : CPoint n → ℂ → CPoint n :=
    fun z t => z₀ + ofR (re (z - z₀)) + t • ofR (im (z - z₀))
  let p : CPoint n → ℂ → Point n :=
    fun z t => re (z - z₀) + t.re • im (z - z₀)
  have hc : Continuous (fun w : CPoint n × ℂ => L w.1 w.2) := by
    unfold L
    fun_prop
  have hp : Continuous (fun w : CPoint n × ℂ => p w.1 w.2) := by
    unfold p
    fun_prop
  have hall : ∀ᶠ z in 𝓝 z₀, ∀ t ∈ Metric.closedBall (0 : ℂ) 1,
      AnalyticAt ℂ (f ∘ L z) t ∧ f (z₀ + ofR (p z t)) = 0 := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun t _ => ?_
    have hL : L z₀ t = z₀ := by simp [L]
    have hP : p z₀ t = 0 := by simp [p]
    have h₁ := hc.tendsto (z₀, t)
    have h₂ := hp.tendsto (z₀, t)
    simp only [hL, hP] at h₁ h₂
    filter_upwards [h₁.eventually hf, h₂.eventually h] with w hw hq
    have ha : AnalyticAt ℂ (L w.1) w.2 :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    exact ⟨hw _ _ ha rfl, hq⟩
  filter_upwards [hall] with z hz
  have hg : AnalyticOnNhd ℂ (fun t => f (L z t)) (Metric.closedBall 0 1) :=
    fun t ht => (hz t ht).1
  have he : ∃ᶠ t in 𝓝[≠] (0 : ℂ), f (L z t) = 0 := by
    apply tendsto_punctured_ofReal.frequently
    apply Eventually.frequently
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with t ht
    have ht' : (t : ℂ) ∈ Metric.closedBall 0 1 := by
      simpa [Metric.mem_closedBall, Real.norm_eq_abs, abs_of_pos ht.1] using ht.2.le
    simpa [p, L, ofR_add, ofR_smul, add_assoc] using (hz (t : ℂ) ht').2
  have hEq := hg.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_closedBall _ _).isPreconnected (by simp) he
  have hI := hEq (show Complex.I ∈ Metric.closedBall 0 1 by simp)
  simpa [L, add_assoc, ofR_re_add_I_smul] using hI

theorem eventuallyEq_zero_of_real {f : CPoint n → ℂ} {z₀ : CPoint n}
    (hf : AnalyticAt ℂ f z₀) (h : ∀ᶠ x : Point n in 𝓝 0, f (z₀ + ofR x) = 0) :
    f =ᶠ[𝓝 z₀] 0 :=
  eventuallyEq_zero_of_real_aux
    (hf.eventually_analyticAt.mono fun _ hz _ _ hγ he => hz.comp_of_eq hγ he) h

/-- Vanishing on a real open patch implies vanishing on the connected domain. -/
theorem eqOn_zero_of_real {f : CPoint n → ℂ} {U : Set (CPoint n)} {z₀ : CPoint n}
    (hf : AnalyticOnNhd ℂ f U) (hU : IsPreconnected U) (hz : z₀ ∈ U)
    (h : ∀ᶠ x : Point n in 𝓝 0, f (z₀ + ofR x) = 0) : Set.EqOn f 0 U :=
  hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU hz
    (eventuallyEq_zero_of_real (hf z₀ hz) h)

end Dulac.Algebra
