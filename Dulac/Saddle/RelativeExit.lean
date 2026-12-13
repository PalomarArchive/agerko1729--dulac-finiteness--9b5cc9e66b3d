module

public import Dulac.Saddle.Marking

@[expose] public section

/-! # Relative exit estimate without any arithmetic condition -/

noncomputable section

open Filter Topology Set Dulac.Recovery

namespace Dulac.Saddle.Prepared

variable {d : Core} (h : Prepared) (ρ : Ratio) (hd : 1 ≤ d.κ * ρ.lower)

lemma closed_real : IsClosed {v : Functions d | RealValues v} := by
  simp only [RealValues,Set.ofPred_forall]
  refine isClosed_iInter fun u ↦ isClosed_iInter fun x ↦ isClosed_iInter fun hx ↦ ?_
  exact isClosed_eq (Complex.imCLM.comp
    (BoundedContinuousFunction.evalCLM ℝ ((u,⟨(x:ℂ),d.real_mem hx⟩) : Box d))).continuous continuous_const

lemma rhs_im {v : Functions d} (hm : RealValues v) (hv : ‖v‖ ≤ h.δ) :
    RealValues (h.rhs ρ hd v) := by
  intro u x hx
  let z : Box d := (u,⟨(x:ℂ),d.real_mem hx⟩)
  have he := (Complex.imCLM.comp (BoundedContinuousFunction.evalCLM ℝ z)).map_tsum
    (h.summable_norm ρ hd hv).of_norm
  change (h.rhs ρ hd v z).im = ∑' i, (h.term ρ hd v i z).im at he
  have hz : v z = ((v z).re:ℂ) := Complex.ext rfl (hm u hx)
  have ht (i : Index) : (h.term ρ hd v i z).im = 0 := by
    change (h.c i • (kernel ρ i z * ((1+v)^(i.2+2)) z)).im = _
    rw [BoundedContinuousFunction.pow_apply]
    change ((h.c i:ℂ) * ((-(ρ.val:ℂ)*x*(indexMode i).value ρ u x) * (1+v z)^(i.2+2))).im = _
    rw [hz,index_real]
    norm_cast
  rw [he]
  simp only [ht,tsum_zero]

lemma picard_im {v : Functions d} (hm : RealValues v) (hv : ‖v‖ ≤ h.δ) :
    RealValues (h.picard ρ hd v) := by
  intro u x hx
  let T : d.domain := ⟨x,d.real_mem hx⟩
  rw [picard,integrate_apply]
  change Complex.imCLM (∫ t in 0..u.val, curve (h.rhs ρ hd v) T t) = 0
  rw [←Complex.imCLM.intervalIntegral_comp_comm
    ((continuous_curve (h.rhs ρ hd v) T).intervalIntegrable 0 u.val)]
  have he (t : ℝ) : Complex.imCLM (curve (h.rhs ρ hd v) T t) = 0 :=
    h.rhs_im ρ hd hm hv (clamp t) hx
  simp only [he,intervalIntegral.integral_zero]

/-- The quotient by the leading monomial tends to one for every positive
ratio. The proof uses only reality of the Picard fixed point. -/
theorem relative_exit :
    ∃ f : ℝ → ℝ, Tendsto (fun s ↦ f s / s^ρ.val) (𝓝[>] 0) (𝓝 1) ∧
      ∀ᶠ s in 𝓝[>] 0, h.passageRelation ρ s (f s) := by
  obtain ⟨d,hk,hb⟩ := h.exists_core ρ
  have hd : 1 ≤ d.κ * ρ.lower := by rw [hk,one_div,inv_mul_cancel₀ ρ.lower_pos.ne']
  obtain ⟨v,hm,hv,he⟩ := h.fixed_in ρ hd hb closed_real (fun _ _ _ ↦ rfl)
    (fun _ hm hv ↦ h.picard_im ρ hd hm hv)
  let x := fun s : ℝ ↦ max (d.L+1) (-Real.log s)
  have hx (s : ℝ) : d.L < x s := (lt_add_one _).trans_le (le_max_left _ _)
  have ht : Tendsto (fun s : ℝ ↦ -Real.log s) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have ht' : Tendsto x (𝓝[>] 0) atTop :=
    tendsto_atTop_mono' _ (Eventually.of_forall fun _ ↦ le_max_right _ _) ht
  let Q := fun s : ℝ ↦ correction v (hx s) 1
  have hQ : Tendsto Q (𝓝[>] 0) (𝓝 0) := by
    have hh := ((localSize_zero ρ).comp ht').mul_const h.budget
    rw [zero_mul] at hh
    apply squeeze_zero_norm _ hh
    intro s
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans
      (h.fixed_local ρ hd hv he (clamp 1,⟨(x s:ℂ),d.real_mem (hx s)⟩))
  refine ⟨fun s ↦ s^ρ.val*(1+Q s),?_,?_⟩
  · have hh := hQ.const_add 1
    rw [add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hs ρ.val).ne').symm
  · filter_upwards [self_mem_nhdsWithin,ht.eventually (eventually_ge_atTop (d.L+1))] with s hs hl
    have he' : x s = -Real.log s := max_eq_right hl
    refine ⟨x s,d.Lpos.trans (hx s),by rw [he',neg_neg,Real.exp_log hs],?_⟩
    have hp := h.passes_fixed ρ hd (hx s) hm hv he
    have hj : Real.exp (-ρ.val * x s) = s^ρ.val := by rw [he',Real.rpow_def_of_pos hs]; congr 1; ring
    rwa [hj] at hp

end Dulac.Saddle.Prepared
