module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

/-!
# Analyticity in the uniform norm

Analyticity can be tested by point evaluation for a uniformly bounded
family of analytic functions. Schwarz's lemma first gives continuity
in the uniform norm. The vector-valued Cauchy formula then follows by
composition with the evaluations. This is the Banach-space step in (4.13).
-/

noncomputable section

open Filter Topology Metric

namespace Dulac.Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem map_circleIntegral (L : E →L[ℂ] ℂ) {f : ℂ → E} {c : ℂ} {r : ℝ}
    (hf : CircleIntegrable f c r) :
    L (∮ z in C(c, r), f z) = ∮ z in C(c, r), L (f z) := by
  unfold circleIntegral
  rw [← L.intervalIntegral_comp_comm hf.out]
  simp only [map_smul]

variable {I : Type*} (ev : I → E →L[ℂ] ℂ)

/-- The evaluations determine the supremum norm. -/
def Norming : Prop :=
  ∀ (v : E) (C : ℝ), 0 ≤ C → (∀ i, ‖ev i v‖ ≤ C) → ‖v‖ ≤ C

namespace Norming

variable {ev} (h : Norming ev)
include h

omit [CompleteSpace E] in
theorem ext {x y : E} (he : ∀ i, ev i x = ev i y) : x = y := by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  exact h _ _ le_rfl fun i => by rw [map_sub, he, sub_self, norm_zero]

omit [CompleteSpace E] in
theorem continuousAt {f : ℂ → E} {U : Set ℂ} {M : ℝ} (hU : IsOpen U)
    (hd : ∀ i, DifferentiableOn ℂ (fun z => ev i (f z)) U)
    (hb : ∀ i z, z ∈ U → ‖ev i (f z)‖ ≤ M) {c : ℂ} (hc : c ∈ U) :
    ContinuousAt f c := by
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.mp hU c hc
  let K := 2 * |M| / r
  have hK : 0 ≤ K := by unfold K; positivity
  have hmaps (i : I) : Set.MapsTo (fun z => ev i (f z)) (ball c r)
      (closedBall (ev i (f c)) (2 * |M|)) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm_sub, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add ((hb i z (hrs hz)).trans (le_abs_self _))
      ((hb i c hc).trans (le_abs_self _)))
  have hbd : ∀ᶠ z in 𝓝 c, ‖f z - f c‖ ≤ K * dist z c := by
    filter_upwards [ball_mem_nhds c hr] with z hz
    refine h _ _ (mul_nonneg hK dist_nonneg) fun i => ?_
    rw [map_sub, ← dist_eq_norm_sub]
    exact Complex.dist_le_div_mul_dist_of_mapsTo_ball ((hd i).mono hrs) (hmaps i) hz
  have ht : Tendsto (fun z => K * dist z c) (𝓝 c) (𝓝 0) := by
    have ht' : Continuous (fun z => K * dist z c) := by fun_prop
    simpa using ht'.tendsto c
  exact tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' hbd ht)

theorem analyticAt {f : ℂ → E} {U : Set ℂ} {M : ℝ} (hU : IsOpen U)
    (hd : ∀ i, DifferentiableOn ℂ (fun z => ev i (f z)) U)
    (hb : ∀ i z, z ∈ U → ‖ev i (f z)‖ ≤ M) {c : ℂ} (hc : c ∈ U) :
    AnalyticAt ℂ f c := by
  obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hc)
  have hcont : ContinuousOn f (sphere c R) :=
    fun _ hz => (h.continuousAt hU hd hb (hsub (sphere_subset_closedBall hz))).continuousWithinAt
  have hint := hcont.circleIntegrable hR.le
  have ha := (hasFPowerSeriesOn_cauchy_integral (R := ⟨R, hR.le⟩) hint hR).analyticAt
  apply ha.congr
  filter_upwards [ball_mem_nhds c hR] with w hw
  have he : CircleIntegrable (fun z => (z - w)⁻¹ • f z) c R := by
    apply ContinuousOn.circleIntegrable hR.le
    refine ((continuousOn_id.sub continuousOn_const).inv₀ ?_).smul hcont
    rintro z hz hzero
    have eq : z = w := sub_eq_zero.mp hzero
    subst z
    exact (mem_ball.mp hw).ne (mem_sphere.mp hz)
  change (2 * Real.pi * Complex.I : ℂ)⁻¹ • (∮ z in C(c, R), (z - w)⁻¹ • f z) = f w
  refine h.ext fun i => ?_
  rw [map_smul, map_circleIntegral (ev i) he]
  simp only [map_smul]
  exact ((hd i).mono (closure_ball_subset_closedBall.trans hsub)).diffContOnCl
    |>.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw

end Norming
end Dulac.Algebra
