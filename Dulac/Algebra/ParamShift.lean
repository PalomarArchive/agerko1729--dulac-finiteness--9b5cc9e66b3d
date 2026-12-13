module

public import Dulac.Algebra.ParamEval
public import Dulac.Algebra.ShiftCoeffs

@[expose] public section

/-!
# The parameter family of a logarithmic shift

The Taylor coefficients have bounded cost after a linear rescaling
of the parameter disc. Changes of direction are compared on the
real parameter interval before analytic continuation to the disc.
-/

noncomputable section

open Filter Topology Metric
open scoped NNReal

namespace Dulac.Algebra

variable {n : ℕ} {A B : Region n} {G : Grids n} {r : ℝ}

theorem Circle.coeff_one_one : Circle.coeff (fun _ : ℂ => (1 : ℂ)) 1 = 0 := by
  have hd : DifferentiableOn ℂ (fun _ : ℂ => (1 : ℂ)) (closedBall 0 1) := differentiableOn_const _
  have hp := (hd.hasFPowerSeriesOnBall (R := (1 : ℝ≥0)) zero_lt_one).hasFPowerSeriesAt
  rw [Circle.coeff_eq]
  exact hp.hasDerivAt.unique (hasDerivAt_const _ _)

namespace ShiftFamily

variable {e : ℂ → CPoint n} {s : ℝ} (h : ShiftFamily A B (fun z => e ((s : ℂ) * z)))
  (p : Family A G r) (hs : 0 < s)

def parameter : Param B G r where
  term k := (h.coeff p k).scale ((s : ℂ)⁻¹ ^ k)
  ρ := s / 2
  pos := half_pos hs
  summable := by
    have hf := (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left p.cost
    refine hf.congr fun k => ?_
    rw [Family.cost_scale, cost_coeff, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le,
      mul_comm (s⁻¹ ^ _), mul_assoc, ← mul_pow]
    rw [← mul_div_assoc, inv_mul_cancel₀ hs.ne']

theorem derivative_constant : ((h.parameter p hs).term 1).full 0 0 = 0 := by
  simp [parameter, Family.full_scale, h.full_coeff, Circle.coeff_one_one]

theorem value_parameter {T : CPoint n} (hT : T ∈ B.common) {z : ℂ} (hz : ‖z‖ < s) :
    (h.parameter p hs).value T z = p.value (T + e z) := by
  have hn : ‖(s : ℂ)⁻¹ * z‖ < 1 := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le, ← div_eq_inv_mul, div_lt_one hs]
    exact hz
  have hv := (h.hasSum p hT hn).tsum_eq
  rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hs.ne')] at hv
  rw [← hv]
  refine tsum_congr fun k => ?_
  simp only [parameter, Family.value_scale, mul_pow]
  ring

end ShiftFamily

theorem Region.translation_parameter (hw : Real.pi / 2 < A.θ) {e : ℂ → CPoint n} {b : Point n}
    (he : AnalyticAt ℂ e 0) (heq : e 0 = ofR b) :
    ∃ s : ℝ, 0 < s ∧ ShiftFamily A (A.translated b) (fun z => e ((s : ℂ) * z)) := by
  have hv := A.eventually_translation hw b
  rw [← heq] at hv
  obtain ⟨R, hR, h⟩ := Metric.eventually_nhds_iff.mp
    (he.eventually_analyticAt.and (he.continuousAt.eventually hv))
  let s := R / 2
  have hs : 0 < s := half_pos hR
  have hz {z : ℂ} (hz : z ∈ outerDisk) : dist ((s : ℂ) * z) 0 < R := by
    rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hs).trans_eq (by simp [s])
  refine ⟨s, hs, A.translated_wide hw b, ?_, fun z hmem => (h (hz hmem)).2⟩
  exact fun z hmem => (h (hz hmem)).1.comp (analyticAt_const.mul analyticAt_id)

theorem Param.analytic (p : Param A G r) {T : CPoint n} (hT : T ∈ A.common) :
    AnalyticOnNhd ℂ (p.value T) (ball 0 p.ρ) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  refine Complex.differentiableOn_tsum_of_summable_norm p.summable (fun _ => by fun_prop) isOpen_ball ?_
  intro k z hz
  rw [norm_mul, norm_pow]
  exact mul_le_mul ((p.term k).norm_value hT) (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz).le _)
    (pow_nonneg (norm_nonneg _) _) (p.term k).cost_nonneg

theorem Param.eq_of_real {H : Grids n} {s : ℝ} (p : Param A G r) (q : Param B H s)
    {d a : Point n} (hd : A.admissible d) (ha : B.admissible a)
    (h : ∀ᶠ x in joint n, x.2.im = 0 → p.values d x.1 x.2 = q.values a x.1 x.2) :
    ∀ᶠ x in joint n, p.values d x.1 x.2 = q.values a x.1 x.2 := by
  have ht : Tendsto Complex.ofReal (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousAt.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  let R := min p.ρ q.ρ
  have hR : 0 < R := lt_min p.pos q.pos
  filter_upwards [tendsto_fst.eventually h.curry, tendsto_fst.eventually (A.eventually_common hd),
    tendsto_fst.eventually (B.eventually_common ha), joint_radius hR] with x he hA hB hz
  have hf : ∃ᶠ z in 𝓝[≠] (0 : ℂ), p.values d x.1 z = q.values a x.1 z := by
    apply ht.frequently
    exact ((ht.mono_right nhdsWithin_le_nhds).eventually he).frequently.mono fun _ h => h rfl
  have hp : AnalyticOnNhd ℂ (p.values d x.1) (ball 0 R) := (p.analytic hA).mono (ball_subset_ball (min_le_left _ _))
  have hq : AnalyticOnNhd ℂ (q.values a x.1) (ball 0 R) := (q.analytic hB).mono (ball_subset_ball (min_le_right _ _))
  exact hp.eqOn_of_preconnected_of_frequently_eq hq (convex_ball _ _).isPreconnected
    (mem_ball_self hR) hf (mem_ball_zero_iff.mpr hz)

end Dulac.Algebra
