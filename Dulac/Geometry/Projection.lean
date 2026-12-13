module

public import Dulac.Geometry.Sphere
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-!
# Central projection (Proposition 7.5(ii))

The quotient of powers in `rate` also works when the exponent of Z
in equation (7.8) is negative.
-/

namespace Dulac.Geometry

open Set Function

noncomputable section

def proj (v : Space) : Plane := (v.1/v.2.2, v.2.1/v.2.2)

def jac (v u : Space) : Plane :=
  ((u.1*v.2.2 - v.1*u.2.2)/v.2.2^2, (u.2.1*v.2.2 - v.2.1*u.2.2)/v.2.2^2)

def rate (n : ℕ) (z : ℝ) : ℝ := z^n / z^2

theorem rate_ne_zero (n : ℕ) {z : ℝ} (hz : z ≠ 0) : rate n z ≠ 0 :=
  div_ne_zero (pow_ne_zero _ hz) (pow_ne_zero _ hz)

def affine (p : Plane) : Space := (p.1, p.2, 1)

theorem scale_affine {v : Space} (hz : v.2.2 ≠ 0) : v.2.2 • affine (proj v) = v := by
  rcases v with ⟨x, y, z⟩
  change z ≠ 0 at hz
  simp [affine, proj, mul_div_cancel₀ _ hz]

/-- Central projection is injective on each tangent plane. -/
theorem jac_inj {v u w : Space} (hs : v ∈ sphere) (hz : v.2.2 ≠ 0)
    (hu : dot v u = 0) (hw : dot v w = 0) (he : jac v u = jac v w) : u = w := by
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  simp only [jac, div_left_inj' (pow_ne_zero _ hz)] at hx hy
  change dot v v = 1 at hs
  unfold dot at hs hu hw
  have h : u.2.2 = w.2.2 := by
    linear_combination v.2.2 * (hu - hw) - v.1 * hx - v.2.1 * hy - (u.2.2 - w.2.2) * hs
  rw [h] at hx hy
  exact Prod.ext (mul_right_cancel₀ hz (sub_left_inj.mp hx))
    (Prod.ext (mul_right_cancel₀ hz (sub_left_inj.mp hy)) h)

theorem jac_cross {v u : Space} (hs : v ∈ sphere) (hu : dot v u = 0) :
    jac v (cross v u) = (-u.2.1 / v.2.2^2, u.1 / v.2.2^2) := by
  have he := cross_cross v u hs hu
  have hx := congrArg (fun q : Space => q.2.1) he
  have hy := congrArg (fun q : Space => q.1) he
  simp only [cross] at hx hy
  apply Prod.ext
  · simp only [jac, cross]
    congr 1
    linear_combination -hx
  · simp only [jac, cross]
    congr 1
    linear_combination hy

variable {P Q : Poly}

theorem Form.jac_velocity (w : Form P Q) {v : Space} (hs : v ∈ sphere) (hz : v.2.2 ≠ 0) :
    jac v (w.velocity v) = rate w.degree v.2.2 • field P Q (proj v) := by
  have he := w.theta_scale v.2.2 (affine (proj v))
  rw [scale_affine hz] at he
  rw [velocity, jac_cross hs (w.orthogonal v), he]
  simp only [theta, affine, w.ha.real_affine, w.hb.real_affine, rate, field]
  simp [eval, div_mul_eq_mul_div]

variable {γ : ℝ → Space} {u : Space} {t : ℝ}

theorem deriv_components (h : HasDerivAt γ u t) :
    HasDerivAt (fun a => (γ a).1) u.1 t ∧ HasDerivAt (fun a => (γ a).2.1) u.2.1 t ∧
    HasDerivAt (fun a => (γ a).2.2) u.2.2 t := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using h.hasFDerivAt.fst.hasDerivAt
  · simpa using h.hasFDerivAt.snd.fst.hasDerivAt
  · simpa using h.hasFDerivAt.snd.snd.hasDerivAt

theorem proj_deriv (h : HasDerivAt γ u t) (hz : (γ t).2.2 ≠ 0) :
    HasDerivAt (proj ∘ γ) (jac (γ t) u) t := by
  obtain ⟨hx, hy, hz'⟩ := deriv_components h
  exact (hx.fun_div hz' hz).prodMk (hy.fun_div hz' hz)

theorem radial_deriv (h : HasDerivAt γ u t) :
    HasDerivAt (fun a => dot (γ a) (γ a)) (2 * dot (γ t) u) t := by
  obtain ⟨hx, hy, hz⟩ := deriv_components h
  have hh := HasDerivAt.add (HasDerivAt.add (hx.mul hx) (hy.mul hy)) (hz.mul hz)
  exact hh.congr_deriv (by unfold dot; ring)

theorem tangent_of_sphere (h : HasDerivAt γ u t) (hs : ∀ a, γ a ∈ sphere) :
    dot (γ t) u = 0 := by
  have he : (fun a => dot (γ a) (γ a)) = fun _ => 1 := funext hs
  have hd := radial_deriv h
  rw [he] at hd
  exact (mul_eq_zero.mp (hd.unique (hasDerivAt_const t 1))).resolve_left two_ne_zero

theorem Form.deriv_project (w : Form P Q) (h : HasDerivAt γ (w.velocity (γ t)) t)
    (hs : γ t ∈ sphere) (hz : (γ t).2.2 ≠ 0) :
    HasDerivAt (proj ∘ γ) (rate w.degree (γ t).2.2 • field P Q (proj (γ t))) t := by
  rw [← w.jac_velocity hs hz]
  exact proj_deriv h hz

end
end Dulac.Geometry
