module

public import Dulac.Saddle.FixedPoint
public import Dulac.Recovery.Trace

@[expose] public section

/-!
# The relative endpoint correction

The local estimate of §5.1 uses the actual logarithmic argument, rather
than only the baseline of the core. It implies the trace is zero.
-/

noncomputable section

open Set Filter Topology Dulac.Recovery

namespace Dulac.Saddle

variable (ρ : Ratio) {d : Core}

def localSize (z : ℂ) : ℝ := ρ.val * (Real.exp (-ρ.lower*z.re) * ‖z‖)

lemma localSize_nonneg (z : ℂ) : 0 ≤ localSize ρ z :=
  mul_nonneg ρ.pos.le (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))

lemma kernel_local (i : Index) (z : Box d) : ‖kernel ρ i z‖ ≤ localSize ρ z.2.val := by
  have h := mul_le_mul_of_nonneg_right (neg_le_neg (index_le ρ i z.1))
    (d.Lpos.trans z.2.property.1).le
  rw [kernel,norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg ρ.pos.le,
    Mode.value,norm_power,localSize,mul_assoc,mul_comm ‖z.2.val‖]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) (norm_nonneg _)) ρ.pos.le

lemma localSize_zero : Tendsto (fun x : ℝ ↦ localSize ρ (x:ℂ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [dominates_linear ρ.lower_pos (ρ.val/ε) 1,eventually_gt_atTop 0] with x hx hx'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (localSize_nonneg _ _),localSize,
    Complex.ofReal_re,Complex.norm_real,Real.norm_of_nonneg hx'.le,neg_mul,Real.exp_neg]
  have h : ρ.val*x/ε < Real.exp (ρ.lower*x) := by rw [← div_mul_eq_mul_div]; linarith
  rw [div_lt_iff₀ he] at h
  rw [mul_left_comm,inv_mul_lt_iff₀ (Real.exp_pos _)]
  exact h

namespace Prepared

variable (h : Prepared) (hd : 1 ≤ d.κ * ρ.lower) {v : Functions d}

lemma rhs_local (hv : ‖v‖ ≤ h.δ) (z : Box d) :
    ‖h.rhs ρ hd v z‖ ≤ localSize ρ z.2.val * h.budget := by
  have hu (i : Index) : ‖h.term ρ hd v i z‖ ≤ localSize ρ z.2.val * majorant h.c h.δ i := by
    have hpow := (((1+v)^(i.2+2)).norm_coe_le_norm z).trans (h.power_norm hv _)
    have he : 0 ≤ localSize ρ z.2.val := localSize_nonneg _ _
    have hh := mul_le_mul (kernel_local ρ i z) hpow (norm_nonneg _) he
    have hn : 1 ≤ ((i.2+2:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ i.2+2 by omega)
    change ‖h.c i • (kernel ρ i z * ((1+v)^(i.2+2)) z)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,norm_mul,majorant]
    refine (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans ?_
    have ht := h.pos
    have he' := le_mul_of_one_le_right
      (show 0 ≤ |h.c i| * (localSize ρ z.2.val * (1+h.δ)^(i.2+2)) by positivity) hn
    convert he' using 1; ring
  have hs := (BoundedContinuousFunction.evalCLM ℝ z).hasSum (h.summable_norm ρ hd hv).of_norm.hasSum
  have ha := h.converges.mul_left (localSize ρ z.2.val)
  have hb := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hu ha
  change HasSum (fun i ↦ h.term ρ hd v i z) (h.rhs ρ hd v z) at hs
  rw [← hs.tsum_eq,budget,← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hb).trans (hb.tsum_le_tsum hu ha)

lemma fixed_local (hv : ‖v‖ ≤ h.δ) (he : v = h.picard ρ hd v) (z : Box d) :
    ‖v z‖ ≤ localSize ρ z.2.val * h.budget := by
  rw [he,picard,integrate_apply]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := localSize ρ z.2.val * h.budget)
    (fun u _ ↦ h.rhs_local ρ hd hv (clamp u,z.2))).trans ?_
  rw [sub_zero,abs_of_nonneg z.1.property.1]
  exact mul_le_of_le_one_right (mul_nonneg (localSize_nonneg _ _) h.budget_nonneg) z.1.property.2

theorem endpoint_zero (hv : ‖v‖ ≤ h.δ) (he : v = h.picard ρ hd v)
    (Q : Ser ρ.grid d ℂ) (hQ : Q.val = modes.endpoint d v) : Ser.coeff ρ.grid d ℂ 0 Q = 0 := by
  let x := fun t : ℝ ↦ max (d.L+1) t
  have hx (t : ℝ) : d.L < x t := (lt_add_one _).trans_le (le_max_left _ _)
  let T : ℝ → d.domain := fun t ↦ ⟨x t,d.real_mem (hx t)⟩
  have ht : Tendsto x atTop atTop :=
    tendsto_atTop_mono' _ (Eventually.of_forall fun t ↦ le_max_right _ _) tendsto_id
  have hc := Ser.tendsto_coeff_zero Q (T := T) ht
  refine tendsto_nhds_unique hc ?_
  have hh := ((localSize_zero ρ).comp ht).mul_const h.budget
  rw [zero_mul] at hh
  apply squeeze_zero_norm _ hh
  intro t
  change ‖Q.val (T t)‖ ≤ _
  rw [hQ]
  exact h.fixed_local ρ hd hv he (⟨1,by simp⟩,T t)

end Prepared
end Dulac.Saddle
