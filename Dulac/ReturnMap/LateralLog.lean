module

public import Dulac.ReturnMap.PairLetter
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

/-! # Splitting the real logarithm of a paired passage (6.32) -/

namespace Dulac.ReturnMap

open Filter Function Dulac.Algebra
open scoped Topology ContDiff

noncomputable section

/-- Write the logarithm of the analytic unit as a germ in the *output*
variable. This retains the full target map. -/
theorem target_log {H : ℂ → ℂ} (h : AnalyticAt ℂ H 0) (hp : H 0 ∈ Complex.slitPlane) :
    ∃ V : ℂ → ℂ, AnalyticAt ℂ V 0 ∧ ∀ᶠ z in 𝓝 0, V (z*H z) = Complex.log (H z) := by
  have hn : H 0 ≠ 0 := Complex.slitPlane_ne_zero hp
  let f := fun z : ℂ => z * H z / H 0
  have hf : AnalyticAt ℂ f 0 := (analyticAt_id.mul h).div_const
  have hz : f 0 = 0 := by simp [f]
  have hd : HasDerivAt f 1 0 := by
    simpa [hn,f] using ((hasDerivAt_id (0 : ℂ)).mul h.differentiableAt.hasDerivAt).div_const (H 0)
  let e := ContinuousLinearEquiv.refl ℂ ℂ
  have he : HasFDerivAt f (e : ℂ →L[ℂ] ℂ) 0 := by
    convert hd.hasFDerivAt using 1
    ext
    simp [e]
  have hc : ContDiffAt ℂ ω f 0 := hf.contDiffAt
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let g := hc.localInverse he hω
  have hg : AnalyticAt ℂ g (f 0) := (hc.to_localInverse he hω).analyticAt
  have hg₀ : g (f 0) = 0 := hc.localInverse_apply_image he hω
  rw [hz] at hg hg₀
  let q := fun z : ℂ => z / H 0
  have hq : AnalyticAt ℂ q 0 := analyticAt_id.div_const
  refine ⟨Complex.log ∘ H ∘ g ∘ q, ?_, ?_⟩
  · exact (((analyticAt_clog hp).comp h).comp_of_eq hg hg₀).comp_of_eq hq (by simp [q])
  · filter_upwards [(hc.hasStrictFDerivAt' he hω).eventually_left_inverse] with z he
    change Complex.log (H (g (f z))) = _
    rw [show g (f z) = z from he]

/-- Although two factors may have nonzero imaginary parts, their
arguments both tend to zero. The principal logarithm therefore adds. -/
theorem lateral_log_add {u v : ℝ → ℂ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : Tendsto u right (𝓝 (a : ℂ))) (hv : Tendsto v right (𝓝 (b : ℂ))) :
    ∀ᶠ s in right, Complex.log (u s * v s) = Complex.log (u s) + Complex.log (v s) := by
  have h₁ := (analyticAt_clog (show (a : ℂ) ∈ Complex.slitPlane from .inl ha)).continuousAt.tendsto.comp hu
  have h₂ := (analyticAt_clog (show (b : ℂ) ∈ Complex.slitPlane from .inl hb)).continuousAt.tendsto.comp hv
  have h₃ : Tendsto (fun s => (Complex.log (u s) + Complex.log (v s)).im) right (𝓝 0) := by
    simpa only [comp_def,Complex.add_im,← Complex.ofReal_log ha.le,← Complex.ofReal_log hb.le,
      Complex.ofReal_im,zero_add] using Complex.continuous_im.continuousAt.tendsto.comp (h₁.add h₂)
  filter_upwards [h₃.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos),
    hu.eventually_ne (Complex.ofReal_ne_zero.mpr ha.ne'),hv.eventually_ne (Complex.ofReal_ne_zero.mpr hb.ne')]
    with s hs hu hv
  simpa [Complex.exp_add,Complex.exp_log hu,Complex.exp_log hv] using Complex.log_exp hs.1 hs.2.le

/-- This identity is in ℂ, with a real left-hand side. -/
theorem Paired.log_split {f : Map} (P : Paired f) :
    ∃ C : Point 1 → ℂ, ∃ V : ℂ → ℂ, InChamber C ∧ AnalyticAt ℂ V 0 ∧
      ∀ᶠ t in right, ((Real.log (f t) + P.A.run t : ℝ) : ℂ) = C (fun _ => t) + V (f t) := by
  have hc : P.hc.expansion 0 ∈ Complex.slitPlane := by rw [P.hc.constant_eq P.cval]; exact .inl P.cp
  have hd : P.H 0 ∈ Complex.slitPlane := by rw [P.dval]; exact .inl P.dp
  obtain ⟨V,hV,he⟩ := target_log P.ha hd
  have hlim : Tendsto (P.H ∘ P.arg) right (𝓝 (P.d : ℂ)) := by
    rw [← P.dval]; exact P.ha.continuousAt.tendsto.comp P.arg_limit
  refine ⟨_,V,P.hc.log hc,hV,?_⟩
  filter_upwards [P.pair_eq,P.eqn,P.arg_limit.eventually he,
    lateral_log_add P.cp P.dp P.coeff_limit hlim,
    P.unit_limit.eventually (lt_mem_nhds (mul_pos P.cp P.dp))] with t hp hval he' hlog hpos
  have hn : f t ≠ 0 := by intro hh; simp [hh] at hpos
  have ha : Real.log (f t / P.A.tag t) = Real.log (f t) + P.A.run t := by
    rw [Action.tag, Real.log_div hn (Real.exp_ne_zero _),Real.log_exp,sub_neg_eq_add]
  change (f t : ℂ) = P.arg t * P.H (P.arg t) at hval
  simp only [comp_apply] at hlog
  rw [← ha,Complex.ofReal_log hpos.le,hp,hlog,hval,he']
  rfl

end
end Dulac.ReturnMap
