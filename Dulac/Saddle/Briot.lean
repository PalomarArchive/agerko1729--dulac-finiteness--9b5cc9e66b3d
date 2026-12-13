module

public import Dulac.Saddle.BriotArcs
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-! # A regular singular equation for the slope of an invariant graph -/

noncomputable section

open Set Filter Topology

namespace Dulac.Saddle.Briot
open Axis

lemma weighted_integral {t γ : ℝ} (ht : 0 ≤ t) (w : Arc) :
    t^γ * (t * ∫ u in 0..1, kern γ w t u) = ∫ u in 0..t, u^γ * run w u := by
  rw [mul_left_comm,←intervalIntegral.integral_const_mul]
  have he : (∫ u in 0..1, t^γ * kern γ w t u) =
      ∫ u in 0..1, (u*t)^γ * run w (u*t) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    change t^γ * (u^γ * run w (u*t)) = (u*t)^γ * run w (u*t)
    rw [Real.mul_rpow hu.1 ht]
    ring
  rw [he]
  simpa only [smul_eq_mul,one_mul,zero_mul] using
    intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1) (fun u ↦ u^γ * run w u) t

lemma arc_eqn {γ x t : ℝ} (hγ : 0 ≤ γ) (ht : t ∈ Ioo (0:ℝ) 1) {z : ℝ → ℝ}
    (hz : DifferentiableAt ℝ z (t*x)) {w : Arc}
    (he : ∀ s ∈ J, z (s*x) = x * (s * ∫ u in 0..1, kern γ w s u)) :
    (t*x) * deriv z (t*x) + γ * z (t*x) = (t*x) * run w t := by
  have hv : (fun s ↦ s^γ * z (s*x)) =ᶠ[𝓝 t]
      (fun s ↦ x * ∫ u in 0..s, u^γ * run w u) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [he s ⟨hs.1.le,hs.2.le⟩,mul_left_comm,weighted_integral hs.1.le]
  have hc : Continuous (fun u ↦ u^γ * run w u) :=
    (Real.continuous_rpow_const hγ).mul (continuous_run w)
  have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_mul x
  have hh := (Real.hasDerivAt_rpow_const (p := γ) (Or.inl ht.1.ne')).mul
    (hz.hasDerivAt.comp t ((hasDerivAt_id t).mul_const x))
  have hl := hh.unique (hd.congr_of_eventuallyEq hv)
  simp only [Function.comp_apply,id_eq,one_mul,Real.rpow_sub_one ht.1.ne'] at hl
  apply mul_left_cancel₀ (Real.rpow_pos_of_pos ht.1 γ).ne'
  field_simp [ht.1.ne'] at hl
  linear_combination hl

/-- Existence on both sides of zero for a regular singular equation. -/
theorem solve {γ : ℝ} (hγ : 0 ≤ γ) {g : Point → ℝ} (hg : AnalyticAt ℝ g 0) :
    ∃ z : ℝ → ℝ, z 0 = 0 ∧ AnalyticAt ℝ z 0 ∧
      ∀ᶠ x in 𝓝 0, x * deriv z x + γ * z x = x * g (x,z x) := by
  obtain ⟨z,h₀,hz,h⟩ := coherent_arcs hγ hg
  have h₂ : Tendsto (fun x : ℝ ↦ 2*x) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun x : ℝ ↦ 2*x) by fun_prop).tendsto 0
  refine ⟨z,h₀,hz,?_⟩
  filter_upwards [h₂.eventually h,hz.eventually_analyticAt] with x hx ha
  obtain ⟨w,hw,he⟩ := hx
  have hi : (1/2:ℝ) * (2*x) = x := by ring
  have hd := arc_eqn (x := 2*x) (t := 1/2) (z := z) hγ (by norm_num)
    (by rw [hi]; exact ha.differentiableAt) he
  rwa [hw (1/2) (by norm_num [J]),hi] at hd

/-- Equivalently the forcing may be any analytic germ vanishing on the vertical axis. -/
theorem solve_axis {γ : ℝ} (hγ : 0 ≤ γ) {f : Point → ℝ}
    (hf : AnalyticAt ℝ f 0) (h₀ : ∀ᶠ y in 𝓝 (0:ℝ), f (0,y) = 0) :
    ∃ z : ℝ → ℝ, z 0 = 0 ∧ AnalyticAt ℝ z 0 ∧
      ∀ᶠ x in 𝓝 0, x * deriv z x + γ * z x = f (x,z x) := by
  obtain ⟨g,hg,_,he⟩ := divide_x hf
  obtain ⟨z,hz₀,hz,h⟩ := solve hγ hg
  have ht : Tendsto z (𝓝 0) (𝓝 0) := by simpa only [hz₀] using hz.continuousAt.tendsto
  have ht' : Tendsto (fun x ↦ (x,z x)) (𝓝 0) (𝓝 (0:Point)) := tendsto_id.prodMk_nhds ht
  refine ⟨z,hz₀,hz,?_⟩
  filter_upwards [ht.eventually h₀,ht'.eventually he,h] with x hx he' hh
  rw [hh,←he',hx,sub_zero]

end Dulac.Saddle.Briot
