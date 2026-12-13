module

public import Dulac.Saddle.Axis
public import Dulac.Surface.Difference

@[expose] public section

/-! # Analytic primitives and factors in saddle coordinates -/

noncomputable section

open Set Filter Topology

namespace Dulac.Saddle.Axis

lemma horizontal : Tendsto (fun x : ℝ ↦ (x,(0:ℝ))) (𝓝 0) (𝓝 (0:Point)) :=
  tendsto_id.prodMk_nhds tendsto_const_nhds

lemma vertical : Tendsto (fun y : ℝ ↦ ((0:ℝ),y)) (𝓝 0) (𝓝 (0:Point)) :=
  tendsto_const_nhds.prodMk_nhds tendsto_id

lemma fst_zero : Tendsto (Prod.fst : Point → ℝ) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
lemma snd_zero : Tendsto (Prod.snd : Point → ℝ) (𝓝 0) (𝓝 0) := continuous_snd.tendsto _

theorem factor_x {f : Point → ℝ} (hf : AnalyticAt ℝ f 0)
    (hz : ∀ᶠ y in 𝓝 (0:ℝ), f (0,y) = 0) :
    ∃ g : Point → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = fderiv ℝ f 0 (1,0) ∧
      ∀ᶠ p in 𝓝 (0:Point), f p = p.1 * g p := by
  obtain ⟨g,hg,h₀,he⟩ := divide_x hf
  refine ⟨g,hg,h₀ 0,?_⟩
  filter_upwards [he,snd_zero.eventually hz] with p hp hy
  rwa [hy,sub_zero] at hp

theorem factor_y {f : Point → ℝ} (hf : AnalyticAt ℝ f 0)
    (hz : ∀ᶠ x in 𝓝 (0:ℝ), f (x,0) = 0) :
    ∃ g : Point → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = fderiv ℝ f 0 (0,1) ∧
      ∀ᶠ p in 𝓝 (0:Point), f p = p.2 * g p := by
  let s := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap
  have hs : s 0 = 0 := s.map_zero
  have ht : Tendsto s (𝓝 0) (𝓝 0) := by simpa only [hs] using s.continuous.tendsto 0
  obtain ⟨g,hg,h₀,he⟩ := factor_x (hf.comp_of_eq (s.analyticAt 0) hs) hz
  refine ⟨g ∘ s,hg.comp_of_eq (s.analyticAt 0) hs,?_,ht.eventually he⟩
  have hd : HasFDerivAt (f ∘ s) (fderiv ℝ f 0 ∘L s) 0 :=
    (show HasFDerivAt f (fderiv ℝ f 0) (s 0) by
      rw [hs]; exact hf.differentiableAt.hasFDerivAt).comp 0 s.hasFDerivAt
  rw [Function.comp_apply,hs,h₀,hd.fderiv]
  rfl

theorem factor_xy {f : Point → ℝ} (hf : AnalyticAt ℝ f 0)
    (hx : ∀ᶠ x in 𝓝 (0:ℝ), f (x,0) = 0) (hy : ∀ᶠ y in 𝓝 (0:ℝ), f (0,y) = 0) :
    ∃ g : Point → ℝ, AnalyticAt ℝ g 0 ∧ ∀ᶠ p in 𝓝 (0:Point), f p = p.1 * p.2 * g p := by
  obtain ⟨h,hh,h₀,he⟩ := factor_x hf hy
  have ha : h 0 = 0 := by
    rw [h₀]
    have hk : HasDerivAt (fun x : ℝ ↦ (x,(0:ℝ))) (1,0) 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 0)
    have hd := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ ↦ (x,(0:ℝ))) 0 hk
    exact hd.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq hx)
  have hhx : ∀ᶠ x in 𝓝 (0:ℝ), h (x,0) = 0 := by
    filter_upwards [horizontal.eventually he,hx] with x he' hx'
    rcases mul_eq_zero.mp (he'.symm.trans hx') with h | h
    · change x = 0 at h
      subst x; exact ha
    · exact h
  obtain ⟨g,hg,_,he'⟩ := factor_y hh hhx
  refine ⟨g,hg,?_⟩
  filter_upwards [he,he'] with p hp hq
  rw [hp,hq,mul_assoc]

theorem primitive {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧ ∀ᶠ x in 𝓝 0, HasDerivAt g (f x) x := by
  let g (x : ℝ) := ∫ u in 0..x, f u
  have he : g = fun x ↦ x * average (fun p : Point ↦ f p.1) (x,0) := by
    funext x
    simpa only [smul_eq_mul,one_mul,zero_mul,g,average,line] using
      (intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1) f x).symm
  have ha : AnalyticAt ℝ (fun p : Point ↦ f p.1) 0 := hf.comp_of_eq analyticAt_fst rfl
  have hg : AnalyticAt ℝ g 0 := by
    rw [he]
    exact analyticAt_id.mul ((analytic_average ha).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl)
  refine ⟨g,hg,by simp [g],?_⟩
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp hf.eventually_analyticAt
  have hc : ContinuousOn f (Metric.ball 0 r) := fun x hx ↦ (h hx).continuousAt.continuousWithinAt
  filter_upwards [Metric.ball_mem_nhds 0 hr] with x hx
  have hi := (convex_ball (0:ℝ) r).ordConnected.uIcc_subset (Metric.mem_ball_self hr) hx
  exact intervalIntegral.integral_hasDerivAt_right (hc.mono hi).intervalIntegrable
    (hc.stronglyMeasurableAtFilter Metric.isOpen_ball x hx) (h hx).continuousAt

/-- Integrate the divided difference of an analytic germ. -/
theorem log_primitive {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧ ∀ᶠ x in 𝓝 0, x * deriv g x = f x - f 0 := by
  obtain ⟨k,hk,_,he⟩ := analytic_difference hf
  have ha : AnalyticAt ℝ (fun x ↦ k x 1) 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ (1:ℝ)).analyticAt _).comp hk
  obtain ⟨g,hg,h₀,hd⟩ := primitive ha
  refine ⟨g,hg,h₀,?_⟩
  filter_upwards [hd,he] with x hx he'
  rw [hx.deriv,he',sub_zero]
  exact (map_smul (k x) x 1).symm.trans (by rw [smul_eq_mul,mul_one])

end Dulac.Saddle.Axis
