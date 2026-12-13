module

public import Dulac.SaddleNode.Passage
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-! # Holomorphic inverse of a transverse complex target coordinate -/

open Filter Set Function Dulac.Saddle Dulac.Saddle.Axis
open scoped Topology ContDiff

noncomputable section
namespace Dulac.SaddleNode

variable {F : Point → Point} {l : ℝ}

lemma extend {F : ℝ → ℂ} (h : AnalyticAt ℝ F 0) :
    ∃ V : ℂ → ℂ, AnalyticAt ℂ V 0 ∧ ∀ᶠ t : ℝ in 𝓝 0, V t = F t := by
  obtain ⟨p,hp⟩ := h
  let q := FormalMultilinearSeries.ofScalars ℂ p.coeff
  have he : q.radius = p.radius := by
    have hh (n : ℕ) : ‖q n‖ = ‖p n‖ := by
      rw [show ‖q n‖ = ‖p.coeff n‖ from FormalMultilinearSeries.ofScalars_norm _ _ _,
        FormalMultilinearSeries.norm_apply_eq_norm_coef]
    simp only [FormalMultilinearSeries.radius,hh]
  have hq := (q.hasFPowerSeriesOnBall (he.symm ▸ hp.radius_pos)).hasFPowerSeriesAt
  refine ⟨q.sum,hq.analyticAt,?_⟩
  have ht : Tendsto Complex.ofReal (𝓝 0) (𝓝 0) := Complex.continuous_ofReal.tendsto 0
  filter_upwards [hasFPowerSeriesAt_iff.mp hp,ht.eventually hq.eventually_hasSum] with t hp hq
  simp only [zero_add,q,FormalMultilinearSeries.ofScalars_apply_eq] at hq
  apply hq.unique
  simpa [Complex.real_smul,smul_eq_mul,mul_comm] using hp

lemma inverse_unit {F : ℝ → ℂ} (hf : AnalyticAt ℝ F 0) (hz : F 0 = 0)
    (hn : deriv F 0 ≠ 0) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ H 0 ≠ 0 ∧
      ∀ᶠ t : ℝ in 𝓝 0, (t:ℂ) = F t * H (F t) := by
  obtain ⟨V,hV,he⟩ := extend hf
  have h₀ : V 0 = 0 := (he.self_of_nhds).trans hz
  have hD : HasDerivAt V (deriv V 0) ((0:ℝ):ℂ) := hV.differentiableAt.hasDerivAt
  have hn' : deriv V 0 ≠ 0 := by
    have h : HasDerivAt F (deriv V 0) 0 := hD.comp_ofReal.congr_of_eventuallyEq
      (he.mono fun _ ht => ht.symm)
    rwa [h.deriv] at hn
  let e := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hn')
  have hde : HasFDerivAt V (e : ℂ →L[ℂ] ℂ) 0 := by
    convert hV.differentiableAt.hasDerivAt.hasFDerivAt using 1
    ext
    simp [e]
  have hc : ContDiffAt ℂ ω V 0 := hV.contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let g := hc.localInverse hde hn
  have hg : AnalyticAt ℂ g (V 0) := (hc.to_localInverse hde hn).analyticAt
  have hg₀ : g (V 0) = 0 := hc.localInverse_apply_image hde hn
  have hleft : g ∘ V =ᶠ[𝓝 0] id := (hc.hasStrictFDerivAt' hde hn).eventually_left_inverse
  have hm := (hg.differentiableAt.hasDerivAt.comp 0 hV.differentiableAt.hasDerivAt).unique
    ((hasDerivAt_id (0:ℂ)).congr_of_eventuallyEq hleft)
  rw [h₀] at hg hg₀ hm
  have hu : deriv g 0 ≠ 0 := by intro h; simp [h] at hm
  obtain ⟨p,hp⟩ := hg
  refine ⟨dslope g 0,⟨p.fslope,hp.has_fpower_series_dslope_fslope⟩,by simpa,?_⟩
  have ht : Tendsto Complex.ofReal (𝓝 0) (𝓝 0) := Complex.continuous_ofReal.tendsto 0
  filter_upwards [he,ht.eventually hleft] with t he h
  change g (V t) = t at h
  rw [he] at h
  simpa [hg₀,h] using (sub_smul_dslope g 0 (F t)).symm

end Dulac.SaddleNode
