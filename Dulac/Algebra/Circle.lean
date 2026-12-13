module

public import Dulac.Algebra.Independent

@[expose] public section

/-!
# Cauchy extraction on the unit circle

The coefficient is a bounded linear functional of the boundary
values. Analyticity in the other variables thus follows from
analyticity with values in the supremum norm.
-/

noncomputable section

open Filter Topology Metric
open scoped BoundedContinuousFunction NNReal

namespace Dulac.Algebra.Circle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

abbrev S := sphere (0 : ℂ) 1

def factor : ℂ := (2 * Real.pi * Complex.I : ℂ)⁻¹

def kernel (n : ℕ) (z : ℂ) := z⁻¹ ^ n * z⁻¹

def coeff (f : ℂ → E) (n : ℕ) := factor • ∮ z in C(0, 1), kernel n z • f z

theorem coeff_eq (f : ℂ → E) (n : ℕ) : coeff f n = (cauchyPowerSeries f 0 1).coeff n := by
  change coeff f n = cauchyPowerSeries f 0 1 n (fun _ => 1)
  rw [cauchyPowerSeries_apply]
  simp only [coeff, factor, kernel, mul_smul, sub_zero, one_div]

theorem norm_kernel (n : ℕ) {z : ℂ} (hz : z ∈ S) : ‖kernel n z‖ = 1 := by
  simp [kernel, mem_sphere_zero_iff_norm.mp hz]

theorem continuousOn_kernel (n : ℕ) : ContinuousOn (kernel n) S := by
  have hi : ContinuousOn (fun z : ℂ => z⁻¹) S := continuousOn_id.inv₀ fun z hz =>
    norm_ne_zero_iff.mp (by rw [id, mem_sphere_zero_iff_norm.mp hz]; exact one_ne_zero)
  exact (hi.pow n).mul hi

theorem integrable (n : ℕ) {f : ℂ → E} (hf : ContinuousOn f S) :
    CircleIntegrable (fun z => kernel n z • f z) 0 1 :=
  ((continuousOn_kernel n).smul hf).circleIntegrable zero_le_one

theorem coeff_congr {f g : ℂ → E} (h : Set.EqOn f g S) (n : ℕ) : coeff f n = coeff g n := by
  unfold coeff
  rw [circleIntegral.integral_congr zero_le_one (fun z hz => congrArg (kernel n z • ·) (h hz))]

theorem norm_coeff {f : ℂ → E} {M : ℝ} (h : ∀ z ∈ S, ‖f z‖ ≤ M) (n : ℕ) : ‖coeff f n‖ ≤ M := by
  refine le_trans (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (C := M) zero_le_one (fun z hz => ?_)) (one_mul M).le
  rw [norm_smul, norm_kernel n hz, one_mul]
  exact h z hz

theorem map_coeff [CompleteSpace E] (L : E →L[ℂ] ℂ) {f : ℂ → E} (hf : ContinuousOn f S) (n : ℕ) :
    L (coeff f n) = coeff (L ∘ f) n := by
  simp only [coeff, map_smul, map_circleIntegral L (integrable n hf), Function.comp_apply]

theorem hasSum [CompleteSpace E] {f : ℂ → E} (h : DifferentiableOn ℂ f (closedBall 0 1))
    {z : ℂ} (hz : ‖z‖ < 1) : HasSum (fun n => z ^ n • coeff f n) (f z) := by
  have hp := h.hasFPowerSeriesOnBall (R := (1 : ℝ≥0)) zero_lt_one
  have he : z ∈ eball 0 (↑(1 : ℝ≥0)) := by
    rw [eball_coe, mem_ball_zero_iff]
    exact hz
  simpa only [coeff_eq, NNReal.coe_one, zero_add, FormalMultilinearSeries.apply_eq_pow_smul_coeff]
    using hp.hasSum he

def extend (f : S →ᵇ ℂ) (z : ℂ) : ℂ := by
  classical
  exact if h : z ∈ S then f ⟨z, h⟩ else 0

theorem extend_apply (f : S →ᵇ ℂ) {z : ℂ} (h : z ∈ S) : extend f z = f ⟨z, h⟩ := by
  rw [extend, dite_eq_left h]

theorem continuousOn_extend (f : S →ᵇ ℂ) : ContinuousOn (extend f) S := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact f.continuous.congr fun z => (extend_apply f z.property).symm

def coeffLinear (n : ℕ) : (S →ᵇ ℂ) →ₗ[ℂ] ℂ where
  toFun f := coeff (extend f) n
  map_add' f g := by
    have h : Set.EqOn (extend (f + g)) (fun z => extend f z + extend g z) S := by
      intro z hz; simp [extend_apply _ hz]
    rw [coeff_congr h]
    simp only [coeff, smul_add, circleIntegral.integral_add (integrable n (continuousOn_extend f))
      (integrable n (continuousOn_extend g))]
  map_smul' a f := by
    have h : Set.EqOn (extend (a • f)) (fun z => a • extend f z) S := by
      intro z hz; simp [extend_apply _ hz]
    rw [coeff_congr h]
    simp only [coeff, smul_comm _ a, circleIntegral.integral_smul, RingHom.id_apply]

def extract (n : ℕ) : (S →ᵇ ℂ) →L[ℂ] ℂ :=
  (coeffLinear n).mkContinuous 1 fun f => by
    rw [one_mul]
    refine norm_coeff (fun z hz => ?_) n
    rw [extend_apply _ hz]
    exact f.norm_coe_le_norm _

variable {m : ℕ} {U : Set (CPoint m)} {M : ℝ} (f : CPoint m → ℂ → ℂ)
  (hc : ∀ x ∈ U, ContinuousOn (f x) S) (hb : ∀ x ∈ U, ∀ z ∈ S, ‖f x z‖ ≤ M)

def raw (x : CPoint m) : S →ᵇ ℂ := by
  classical
  exact if hx : x ∈ U then BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => f x z.val) (continuousOn_iff_continuous_domRestrict.mp (hc x hx))
    M (fun z => hb x hx z.val z.property) else 0

theorem raw_apply {x : CPoint m} (hx : x ∈ U) (z : S) : raw f hc hb x z = f x z.val := by
  rw [raw, dite_eq_left hx]; rfl

include hc hb in
theorem analytic_coeff (hU : IsOpen U) (ha : ∀ z ∈ S, CurveAnalytic (fun x => f x z) U) (n : ℕ) :
    CurveAnalytic (fun x => coeff (f x) n) U := by
  have h : CurveAnalytic (raw f hc hb) U := by
    refine CurveAnalytic.of_norming (ev := BoundedContinuousFunction.evalCLM ℂ) (M := M)
      (fun _ _ hC he => (BoundedContinuousFunction.norm_le hC).mpr he) hU ?_ ?_
    · intro z γ t hγ ht
      refine (ha z.val z.property hγ ht).congr ?_
      filter_upwards [hγ.continuousAt.eventually (hU.mem_nhds ht)] with x hx
      exact (raw_apply f hc hb hx z).symm
    · intro z x hx
      change ‖raw f hc hb x z‖ ≤ M
      rw [raw_apply _ _ _ hx]
      exact hb _ hx _ z.property
  intro γ t hγ ht
  refine (h.linear (extract n) hγ ht).congr ?_
  filter_upwards [hγ.continuousAt.eventually (hU.mem_nhds ht)] with x hx
  refine coeff_congr (fun z hz => ?_) n
  rw [extend_apply _ hz, raw_apply _ _ _ hx]

end Dulac.Algebra.Circle
