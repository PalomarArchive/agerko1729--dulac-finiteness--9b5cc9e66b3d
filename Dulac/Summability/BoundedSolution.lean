module

public import Dulac.Summability.Resolvent

@[expose] public section

/-!
# Uniqueness and estimates on the common sector

A bounded solution can be integrated along either characteristic.
For the sign adapted to the eigenvalue the remote endpoint tends
to zero. This gives an estimate that does not require a presentation.
-/

noncomputable section

open Filter Topology MeasureTheory Set

namespace Dulac.Summability.Domain

variable (A : Domain) {a : ℝ}

theorem flow_succ_pow {e x t : ℂ} (hd : A.den e x t ∈ Complex.slitPlane) :
    A.flow e x t ^ (A.k + 1) = x ^ (A.k + 1) * A.jac e x t := by
  rw [pow_succ, A.flow_pow (Complex.slitPlane_ne_zero hd), flow, jac, pow_succ]
  ring

theorem along {e x : ℂ} {t : ℝ} (he : A.Ray e) (hx : x ∈ A.common) (ht : 0 ≤ t)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f A.common) :
    HasDerivAt (fun t : ℝ => A.integrand e a f x t)
      (-(e / A.k) * A.integrand e a (A.op a f) x t) t := by
  obtain ⟨hd, hy⟩ := A.common_flow he hx ht
  refine (A.integrand_t a hd (hf.differentiableAt (A.isOpen_common.mem_nhds hy))).comp_ofReal.congr_deriv ?_
  rw [integrand, integrand, op, A.flow_succ_pow hd, integrandDx]
  ring

theorem diff_op {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f A.common) :
    DifferentiableOn ℂ (A.op a f) A.common := by
  intro x hx
  have hd := hf.analyticOnNhd A.isOpen_common x hx
  exact (((analyticAt_id.pow _).mul hd.deriv).add (analyticAt_const.mul hd)).differentiableAt.differentiableWithinAt

theorem bound_along {x : ℂ} (hx : x ∈ A.common) {f : ℂ → ℂ} {N : ℝ}
    (hb : ∀ x ∈ A.common, ‖f x‖ ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    ‖A.integrand (A.ray a) a f x t‖ ≤ Real.exp (-A.damping |a| * t) * N := by
  rw [integrand, norm_mul, norm_weight]
  exact mul_le_mul_of_nonneg_left (hb _ (A.common_flow (A.ray_ok a) hx ht).2) (Real.exp_pos _).le

theorem bound_solution (ha : a ≠ 0) {f : ℂ → ℂ} {M N : ℝ} (hf : DifferentiableOn ℂ f A.common)
    (hm : ∀ x ∈ A.common, ‖f x‖ ≤ M) (hn : ∀ x ∈ A.common, ‖A.op a f x‖ ≤ N)
    {x : ℂ} (hx : x ∈ A.common) : ‖f x‖ ≤ (4 / A.a / |a|) * N := by
  let e := A.ray a
  let s := A.damping |a|
  let F := fun t : ℝ => A.integrand e a f x t
  let G := fun t : ℝ => A.integrand e a (A.op a f) x t
  have hs : 0 < s := A.damping_pos (abs_pos.mpr ha)
  have hN := (norm_nonneg _).trans (hn x hx)
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt F (-(e / A.k) * G t) t :=
    A.along (A.ray_ok a) hx ht hf
  have hc (t : ℝ) (ht : 0 ≤ t) : ContinuousAt G t :=
    (A.along (a := a) (A.ray_ok a) hx ht (A.diff_op hf)).continuousAt
  have hlim : Tendsto F atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun t => Real.exp (-s * t) * M)
    · exact (eventually_ge_atTop 0).mono fun _ ht => A.bound_along hx hm ht
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hs))).mul_const M
  have ht := (hlim.const_sub (F 0)).norm
  have hz : F 0 = f x := by simp [F]
  rw [sub_zero, hz] at ht
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hi : IntervalIntegrable G volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact fun u hu => (hc u hu.1).continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => hd u ((uIcc_of_le ht) ▸ hu).1) (hi.const_mul (-(e / A.k)))
  rw [intervalIntegral.integral_const_mul, hz] at he
  have hb : ‖∫ u in (0 : ℝ)..t, G u‖ ≤ ∫ u in (0 : ℝ)..t, Real.exp (-s * u) * N := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht
      (Eventually.of_forall fun u hu => A.bound_along hx hn hu.1.le) ?_
    exact (show Continuous (fun u : ℝ => Real.exp (-s * u) * N) by fun_prop).intervalIntegrable _ _
  rw [intervalIntegral.integral_mul_const] at hb
  have hb' := hb.trans (mul_le_mul_of_nonneg_right (integral_decay hs 0 t) hN)
  rw [mul_zero, Real.exp_zero, one_div] at hb'
  rw [norm_sub_rev, ← he, norm_mul, norm_neg]
  refine (mul_le_mul_of_nonneg_left hb' (norm_nonneg _)).trans ?_
  rw [← mul_assoc, ← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (A.norm_ray_ratio ha) hN

end Dulac.Summability.Domain
