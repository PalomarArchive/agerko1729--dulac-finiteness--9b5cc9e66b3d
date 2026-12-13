module

public import Dulac.Dynamics.AnalyticReturn
public import Dulac.Dynamics.ProjectiveSection

@[expose] public section

/-!
# Analytic sections of spherical trajectories

Coordinates in the plane perpendicular to the normal vector are
chosen along the basepoint and a cross product. The sphere equation
uniquely determines the first coordinate near the basepoint.
-/

namespace Dulac.Geometry

open Set Filter
open scoped Topology

variable {P Q : Poly}

theorem Form.preservesPeriodic (w : Form P Q) : PreservesPeriodic w.velocity sphere := by
  rintro _ ⟨γ, hd, _, _, rfl⟩ ⟨_, ⟨a, rfl⟩, ha⟩ _ ⟨b, rfl⟩
  have hz (t : ℝ) : HasDerivAt (fun u => dot (γ u) (γ u)) 0 t := by
    simpa only [w.tangent, mul_zero] using radial_deriv (hd t)
  exact (is_const_of_deriv_eq_zero (fun t => (hz t).differentiableAt)
    (fun t => (hz t).deriv) b a).trans ha

private theorem dot_cross_right (x n : Space) : dot n (cross x n) = 0 := by
  unfold dot cross
  ring

private theorem dot_cross_self {x n : Space} (hx : x ∈ sphere) (he : dot x n = 0) :
    dot (cross x n) (cross x n) = dot n n := by
  have h : dot (cross x n) (cross x n) = dot x x * dot n n - (dot x n)^2 := by
    unfold dot cross
    ring
  simpa [show dot x x = 1 from hx, he] using h

private theorem frame_identity (x n y : Space) :
    (dot x x * dot n n - (dot x n)^2) • y =
      (dot n n * dot x y - dot x n * dot n y) • x +
      (dot x x * dot n y - dot x n * dot x y) • n +
      dot (cross x n) y • cross x n := by
  simp [dot, cross, Prod.ext_iff]
  refine ⟨?_, ?_, ?_⟩ <;> ring

private theorem frame_expansion {x n y : Space}
    (hx : x ∈ sphere) (he : dot x n = 0) (hn : n ≠ 0) (hy : dot n y = 0) :
    dot x y • x + (dot (cross x n) y / dot n n) • cross x n = y := by
  have hf := frame_identity x n y
  simp [show dot x x = 1 from hx, he, hy] at hf
  have h := congrArg (fun v => (dot n n)⁻¹ • v) hf.symm
  simpa only [smul_add, smul_smul, ← mul_assoc, inv_mul_cancel₀ (dot_self_pos hn).ne',
    one_mul, one_smul, div_eq_inv_mul] using h

private theorem dot_lcomb (n x b : Space) (t r : ℝ) :
    dot n (t • x + r • b) = t * dot n x + r * dot n b := by
  rw [← dotMap_apply, map_add, map_smul, map_smul]
  rfl

theorem analyticSection_great {X : Space → Space} {x n : Space} {U : Set Space}
    (hx : x ∈ sphere) (he : dot x n = 0) (hn : n ≠ 0)
    (htr : dot n (X x) ≠ 0) (hU : U ∈ 𝓝 x) :
    Nonempty (AnalyticSection X sphere (greatSection n U) x) := by
  let b := cross x n
  let k (y : Space) := dot b y / dot n n
  have hk : Continuous k := (dotMap _).continuous.div_const _
  have hx' : dot x x = 1 := hx
  have hnx : dot n x = 0 := (dot_comm _ _).trans he
  have hbx : dot b x = 0 := (dot_comm _ _).trans (dot_cross x n)
  have hbb : dot b b = dot n n := dot_cross_self hx he
  have hk₀ : k x = 0 := by simp [k, hbx]
  let v (p : ℝ × ℝ) := p.2 • x + p.1 • b
  have hv₀ : v (0,1) = x := by simp [v]
  let q (p : ℝ × ℝ) := dot (v p) (v p)
  have hq : AnalyticAt ℝ q (0,1) := by
    have h : AnalyticAt ℝ v (0,1) :=
      (analyticAt_snd.smul analyticAt_const).add (analyticAt_fst.smul analyticAt_const)
    have ha := analyticAt_fst.comp h
    have hb := analyticAt_fst.comp (analyticAt_snd.comp h)
    have hc := analyticAt_snd.comp (analyticAt_snd.comp h)
    exact ((ha.mul ha).add (hb.mul hb)).add (hc.mul hc)
  have hdv : HasDerivAt (fun t => v (0,t)) x 1 := by
    simpa [v] using (hasDerivAt_id' (1 : ℝ)).smul_const x
  have hdq : deriv (fun t => q (0,t)) 1 ≠ 0 := by
    rw [show deriv (fun t => q (0,t)) 1 = 2 * dot (v (0,1)) x from
      (radial_deriv hdv).deriv, hv₀, hx', mul_one]
    exact two_ne_zero
  obtain ⟨u, hu₀, hu, huq, huuniq⟩ := analytic_event hq hdq
  let σ (r : ℝ) := v (r,u r)
  have hσ : AnalyticAt ℝ σ 0 := (hu.smul analyticAt_const).add (analyticAt_id.smul analyticAt_const)
  have hσ₀ : σ 0 = x := by simp only [σ, hu₀, hv₀]
  have hg (r : ℝ) : dot n (σ r) = 0 := by
    simp only [σ, v, dot_lcomb, hnx, show dot n b = 0 from dot_cross_right x n, mul_zero, add_zero]
  have hks (r : ℝ) : k (σ r) = r := by
    simp only [k, σ, v, dot_lcomb, hbx, hbb, mul_zero, zero_add,
      mul_div_cancel_right₀ _ (dot_self_pos hn).ne']
  have hσU : ∀ᶠ r in 𝓝 0, σ r ∈ U := hσ.continuousAt (hσ₀.symm ▸ hU)
  refine ⟨⟨dotMap n, σ, k, hσ₀, (dotMap n).analyticAt x, ?_, hσ, hk.continuousAt,
    ?_, ?_, ?_⟩⟩
  · rwa [ContinuousLinearMap.fderiv]
  · filter_upwards [huq, hσU] with r hr hm
    exact ⟨⟨hr.trans (by simp only [q, hv₀, hx']), hm, hg r⟩, hks r⟩
  · filter_upwards [hU] with y hy _ hz
    exact ⟨hy, hz.trans hnx⟩
  · have hc : Tendsto (fun y => (k y, dot x y)) (𝓝 x) (𝓝 (0,1)) := by
      simpa only [dotMap_apply, hk₀, hx'] using (hk.prodMk (dotMap x).continuous).tendsto x
    filter_upwards [hc.eventually huuniq] with y hy hm
    have heq : v (k y, dot x y) = y := frame_expansion hx he hn hm.2.2
    have hqeq : q (k y, dot x y) = q (0,1) := by
      simp only [q, heq, hv₀, hx']
      exact hm.1
    have hu' : u (k y) = dot x y := hy.mp hqeq
    exact (congrArg (fun t => v (k y,t)) hu').trans heq

end Dulac.Geometry
