module

public import Dulac.Geometry.Projective
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The spherical field (Proposition 7.5(i))

The sphere is the locus x²+y²+z²=1 in a product of real lines.
The product norm is used only for topology and differentiability.
-/

namespace Dulac.Geometry

open Set

abbrev Space := ℝ × ℝ × ℝ

def dot (v u : Space) : ℝ := v.1*u.1 + v.2.1*u.2.1 + v.2.2*u.2.2

def sphere : Set Space := {v | dot v v = 1}

def cross (v u : Space) : Space :=
  (v.2.1*u.2.2 - v.2.2*u.2.1, v.2.2*u.1 - v.1*u.2.2, v.1*u.2.1 - v.2.1*u.1)

theorem dot_cross (v u : Space) : dot v (cross v u) = 0 := by
  unfold dot cross
  ring

/-- Equation (7.12), in vector form. -/
theorem cross_cross (v u : Space) (hs : v ∈ sphere) (hd : dot v u = 0) :
    cross (cross v u) v = u := by
  change dot v v = 1 at hs
  unfold dot at hs hd
  apply Prod.ext
  · simp only [cross]
    linear_combination u.1 * hs - v.1 * hd
  apply Prod.ext
  · simp only [cross]
    linear_combination u.2.1 * hs - v.2.1 * hd
  · simp only [cross]
    linear_combination u.2.2 * hs - v.2.2 * hd

noncomputable section

def complexify (v : Space) : CSpace := (v.1, v.2.1, v.2.2)

def quadric (v : CSpace) : ℂ := v.1*v.1 + v.2.1*v.2.1 + v.2.2*v.2.2

theorem complexify_injective : Function.Injective complexify := by
  have hl : Function.LeftInverse (fun v : CSpace => (v.1.re, v.2.1.re, v.2.2.re)) complexify :=
    fun _ => rfl
  exact hl.injective

theorem quadric_scale (t : ℂ) (u : CSpace) : quadric (cscale t u) = t^2 * quadric u := by
  unfold quadric cscale
  ring

theorem quadric_real (v : Space) : quadric (complexify v) = (dot v v : ℝ) := by
  simp [quadric, complexify, dot]

def rvalue (F : Poly3) (v : Space) : ℝ := r3 F v.1 v.2.1 v.2.2

theorem analytic_rvalue (F : Poly3) (v : Space) : AnalyticAt ℝ (rvalue F) v := by
  apply AnalyticAt.aeval_mvPolynomial (f := fun w : Space => ![w.1, w.2.1, w.2.2]) _ F
  intro i
  fin_cases i
  · exact analyticAt_fst
  · exact analyticAt_fst.comp analyticAt_snd
  · exact analyticAt_snd.comp analyticAt_snd

variable {P Q : Poly} {F : Poly3} {n : ℕ}

theorem Lifts.real_scale (h : Lifts P n F) (t : ℝ) (v : Space) :
    rvalue F (t • v) = t^n * rvalue F v := by
  have he := h.scale t v.1 v.2.1 v.2.2
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_pow, v3_real] at he
  exact Complex.ofReal_injective he

theorem Lifts.real_affine (h : Lifts P n F) (x y : ℝ) :
    rvalue F (x,y,1) = eval P (x,y) := by
  have he := h.along x y (↑(1 : ℝ))
  rw [Complex.ofReal_one, one_mul, one_mul, one_pow, one_mul, ← Complex.ofReal_one,
    v3_real, v2_real] at he
  exact Complex.ofReal_injective he

def Form.theta (w : Form P Q) (v : Space) : Space :=
  (rvalue w.a v, rvalue w.b v, rvalue w.c v)

/-- Equation (7.6). Restrict trajectories of this ambient polynomial field to the sphere. -/
def Form.velocity (w : Form P Q) (v : Space) : Space := cross v (w.theta v)

theorem Form.theta_scale (w : Form P Q) (t : ℝ) (v : Space) :
    w.theta (t • v) = t^w.degree • w.theta v := by
  unfold theta
  rw [w.ha.real_scale, w.hb.real_scale, w.hc.real_scale]
  rfl

theorem Form.orthogonal (w : Form P Q) (v : Space) : dot v (w.theta v) = 0 := by
  have h := w.euler v.1 v.2.1 v.2.2
  simp only [v3_real, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_zero] at h
  exact Complex.ofReal_injective h

theorem Form.tangent (w : Form P Q) (v : Space) : dot v (w.velocity v) = 0 :=
  dot_cross v (w.theta v)

theorem Form.analytic_velocity (w : Form P Q) : AnalyticOnNhd ℝ w.velocity univ := by
  intro v _
  have hx : AnalyticAt ℝ (fun u : Space => u.1) v := analyticAt_fst
  have hy : AnalyticAt ℝ (fun u : Space => u.2.1) v := analyticAt_fst.comp analyticAt_snd
  have hz : AnalyticAt ℝ (fun u : Space => u.2.2) v := analyticAt_snd.comp analyticAt_snd
  have ha := analytic_rvalue w.a v
  have hb := analytic_rvalue w.b v
  have hc := analytic_rvalue w.c v
  exact ((hy.mul hc).sub (hz.mul hb)).prod
    (((hz.mul ha).sub (hx.mul hc)).prod ((hx.mul hb).sub (hy.mul ha)))

theorem Form.velocity_eq_zero_iff (w : Form P Q) {v : Space} (hs : v ∈ sphere) :
    w.velocity v = 0 ↔ w.theta v = 0 := by
  constructor
  · intro h
    rw [← cross_cross v (w.theta v) hs (w.orthogonal v), ← velocity, h]
    simp [cross, Prod.ext_iff]
  · intro h
    simp [velocity, h, cross, Prod.ext_iff]

theorem Form.finite_zeros (w : Form P Q) (h : IsRelPrime P Q) :
    {v ∈ sphere | w.velocity v = 0}.Finite := by
  have hf := w.finite_normalized h quadric (d := 2) (by decide) quadric_scale
  refine (hf.preimage complexify_injective.injOn).subset ?_
  rintro v ⟨hs, hv⟩
  have ht := (w.velocity_eq_zero_iff hs).mp hv
  refine ⟨?_, ?_⟩
  · simpa [singular, complexify, v3_real, theta, rvalue, Prod.ext_iff] using ht
  · rw [quadric_real, show dot v v = 1 from hs, Complex.ofReal_one]

end
end Dulac.Geometry
