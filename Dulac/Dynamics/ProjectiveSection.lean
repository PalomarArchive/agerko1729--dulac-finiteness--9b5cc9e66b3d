module

public import Dulac.Dynamics.Collar
public import Dulac.Dynamics.Transverse
public import Dulac.Geometry.Compactification

@[expose] public section

/-!
# Transverse planes in the spherical compactification

The intersection of a small convex ball with a plane through the
origin defines a local section on the sphere. Even at infinity,
transversality passes to affine line segments between projected
upper-hemisphere intersections.
-/

namespace Dulac.Geometry

open Set Function Filter
open scoped Topology

noncomputable section
variable {P Q : Poly}

def dotMap (n : Space) : Space →L[ℝ] ℝ :=
  n.1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
    n.2.1 • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
    n.2.2 • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

@[simp] theorem dotMap_apply (n v : Space) : dotMap n v = dot n v := rfl

theorem dot_comm (n v : Space) : dot n v = dot v n := by unfold dot; ring

theorem dot_self_pos {v : Space} (h : v ≠ 0) : 0 < dot v v := by
  by_contra! hn
  unfold dot at hn
  have h₁ : v.1 ^ 2 = 0 := by nlinarith [sq_nonneg v.2.1, sq_nonneg v.2.2]
  have h₂ : v.2.1 ^ 2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2.2]
  have h₃ : v.2.2 ^ 2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2.1]
  exact h (Prod.ext (sq_eq_zero_iff.mp h₁) (Prod.ext (sq_eq_zero_iff.mp h₂) (sq_eq_zero_iff.mp h₃)))

theorem Form.velocity_scale (w : Form P Q) (r : ℝ) (v : Space) :
    w.velocity (r • v) = (r * r^w.degree) • w.velocity v := by
  unfold Form.velocity
  rw [w.theta_scale]
  simp [cross, Prod.ext_iff]
  constructor
  · ring
  constructor <;> ring

/-- A transverse open neighbourhood in a plane through the origin. -/
def greatSection (n : Space) (U : Set Space) : Set Space := {y ∈ U | dot n y = 0}

theorem Form.exists_transverse_ball (w : Form P Q) {x : Space} (hx : w.velocity x ≠ 0) :
    ∃ U : Set Space, IsOpen U ∧ x ∈ U ∧ Convex ℝ U ∧
      ∀ y ∈ U, dot (w.velocity x) (w.velocity y) ≠ 0 := by
  have hc : Continuous (fun y => dot (w.velocity x) (w.velocity y)) :=
    (dotMap _).continuous.comp w.analytic_velocity.continuous
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_ne_fun hc continuous_const).mem_nhds (dot_self_pos hx).ne')
  exact ⟨Metric.ball x r, Metric.isOpen_ball, Metric.mem_ball_self hr, convex_ball _ _, hsub⟩

theorem greatSection_transverse {X : Space → Space} {U C : Set Space} {n y : Space}
    (ho : IsOpen U) (hy : y ∈ greatSection n U) (htr : dot n (X y) ≠ 0) :
    ContainsTransversalAt X C (greatSection n U) y :=
  ⟨U, dotMap n, dotMap n, ho, hy.1, (dotMap n).continuous.continuousOn,
    hy.2, (dotMap n).hasFDerivAt, htr, fun _ hm _ hz => ⟨hm, hz⟩⟩

private theorem dot_velocity_affine (w : Form P Q) {n : Space} {p : Plane}
    (h : dot n (affine p) = 0) :
    dot n (w.velocity (affine p)) =
      (1 + p.1^2 + p.2^2) * (n.1 * (field P Q p).1 + n.2.1 * (field P Q p).2) := by
  have hn : n.2.2 = -(n.1 * p.1 + n.2.1 * p.2) := by
    simp only [dot, affine, mul_one] at h
    linarith
  simp only [dot, Form.velocity, cross, Form.theta, affine, w.ha.real_affine, w.hb.real_affine,
    w.hc.real_affine, field, hn]
  simp [angular, eval]
  ring

private theorem det_ne_of_dot {a b : ℝ} {u v : Plane}
    (hu : a * u.1 + b * u.2 ≠ 0) (hv : a * v.1 + b * v.2 = 0) (hn : v ≠ 0) :
    det u v ≠ 0 := by
  intro hd
  unfold det at hd
  have h₁ : (a * u.1 + b * u.2) * v.1 = 0 := by
    linear_combination u.1 * hv - b * hd
  have h₂ : (a * u.1 + b * u.2) * v.2 = 0 := by
    linear_combination u.2 * hv + a * hd
  exact hn (Prod.ext ((mul_eq_zero.mp h₁).resolve_left hu) ((mul_eq_zero.mp h₂).resolve_left hu))

private theorem projected_line {n a : Space} (ha : a ∈ upper) (hn : dot n a = 0) :
    n.1 * (proj a).1 + n.2.1 * (proj a).2 + n.2.2 = 0 := by
  simp only [proj]
  field_simp [ha.2.ne']
  unfold dot at hn
  linarith

/-- A chord in projective coordinates is a positive multiple of
a convex combination of its two spherical endpoints. -/
private theorem projective_chord {U : Set Space} (hc : Convex ℝ U)
    {a b : Space} (ha : a ∈ upper) (hb : b ∈ upper) (haU : a ∈ U) (hbU : b ∈ U)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    ∃ z ∈ U, ∃ c : ℝ, 0 < c ∧ affine (proj a + t • (proj b - proj a)) = c • z := by
  let u := (1-t) / a.2.2
  let v := t / b.2.2
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr ht.2) ha.2.le
  have hv : 0 ≤ v := div_nonneg ht.1 hb.2.le
  let c := u + v
  have hp : 0 < c := by
    rcases ht.1.eq_or_lt with rfl | ht'
    · exact add_pos_of_pos_of_nonneg (div_pos (by norm_num) ha.2) hv
    · exact add_pos_of_nonneg_of_pos hu (div_pos ht' hb.2)
  let z := (u/c) • a + (v/c) • b
  have hz : z ∈ U := hc haU hbU (div_nonneg hu hp.le) (div_nonneg hv hp.le)
    (by rw [← add_div, div_self hp.ne'])
  refine ⟨z, hz, c, hp, ?_⟩
  have he (r : ℝ) : c * (r / c) = r := by field_simp
  rw [show c • z = u • a + v • b by simp [z, smul_add, smul_smul, he]]
  simp [affine, proj, Prod.ext_iff, u, v]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [ha.2.ne', hb.2.ne'] <;> ring

theorem Form.projected_transverse (w : Form P Q) {n : Space} {U : Set Space}
    (hc : Convex ℝ U) (htr : ∀ y ∈ U, dot n (w.velocity y) ≠ 0)
    {a b : Space} (ha : a ∈ upper) (hb : b ∈ upper)
    (has : a ∈ greatSection n U) (hbs : b ∈ greatSection n U) (hne : a ≠ b)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    det (field P Q (proj a + t • (proj b - proj a))) (proj b - proj a) ≠ 0 := by
  let d := proj b - proj a
  let p := proj a + t • d
  have ha' := projected_line ha has.2
  have hb' := projected_line hb hbs.2
  have hd : n.1 * d.1 + n.2.1 * d.2 = 0 := by
    simp only [d, Prod.fst_sub, Prod.snd_sub]
    linarith
  have he : dot n (affine p) = 0 := by
    simp [dot, affine, p]
    linear_combination ha' + t * hd
  obtain ⟨z, hz, c, hp, heq⟩ := projective_chord hc ha hb has.1 hbs.1 ht
  have hn : dot n (w.velocity (affine p)) ≠ 0 := by
    rw [show affine p = c • z from heq, w.velocity_scale, ← dotMap_apply, map_smul]
    exact mul_ne_zero (mul_ne_zero hp.ne' (pow_ne_zero _ hp.ne')) (htr z hz)
  rw [dot_velocity_affine w he] at hn
  exact det_ne_of_dot (right_ne_zero_of_mul hn) hd
    (sub_ne_zero.mpr (fun h => hne (proj_injOn ha hb h.symm)))

end
end Dulac.Geometry
