module

public import Dulac.Summability.Characteristic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Exponential weights for the two nonresonant signs

Both integration rays enter both half-planes, and their real
parts give exponential decay proportional to the eigenvalue.
-/

noncomputable section

open Filter Topology MeasureTheory Set

namespace Dulac.Summability.Domain

variable (A : Domain) (a : ℝ)

def ray : ℂ := ⟨if 0 ≤ a then A.a / 2 else -(A.a / 2), -1⟩

theorem ray_re : a * (A.ray a).re = |a| * A.a / 2 := by
  unfold ray
  split
  · rename_i h
    rw [abs_of_nonneg h]; ring
  · rename_i h
    rw [abs_of_neg (lt_of_not_ge h)]; ring

theorem ray_ok : A.Ray (A.ray a) := by
  have h : |(A.ray a).re| = A.a / 2 := by
    unfold ray
    split <;> simp [abs_of_pos (half_pos A.pos)]
  have hl := (abs_le.mp h.le).1
  constructor
  · change 0 ≤ (A.ray a).re - A.a * (-1)
    linarith [A.pos]
  · change 0 ≤ (A.ray a).re - 1 * (-1)
    linarith [A.small]
  · have hb := norm_add_le (((A.ray a).re : ℝ) : ℂ) (((A.ray a).im : ℂ) * Complex.I)
    rw [Complex.re_add_im, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, h] at hb
    change ‖A.ray a‖ ≤ A.a / 2 + ‖((-1 : ℝ) : ℂ)‖ at hb
    norm_num at hb
    linarith [A.small]

def damping (t : ℝ) := t * A.a / (2 * A.k)

theorem damping_pos {t : ℝ} (ht : 0 < t) : 0 < A.damping t :=
  div_pos (mul_pos ht A.pos) (mul_pos (by norm_num) (Nat.cast_pos.mpr A.rank))

theorem damping_mono : Monotone A.damping := fun _ _ h =>
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h A.pos.le) (by positivity)

theorem norm_weight (t : ℝ) :
    ‖A.dampingFactor (A.ray a) a t‖ = Real.exp (-A.damping |a| * t) := by
  rw [dampingFactor, Complex.norm_exp, ← Complex.ofReal_natCast, div_eq_mul_inv, ← Complex.ofReal_inv]
  congr 1
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, zero_mul, ← mul_assoc, ray_re, damping]
  ring

theorem norm_ray_ratio {a : ℝ} (h : a ≠ 0) :
    ‖A.ray a / A.k‖ / A.damping |a| ≤ 4 / A.a / |a| := by
  rw [norm_div, Complex.norm_natCast]
  have hp := A.damping_pos (abs_pos.mpr h)
  have hk : (0 : ℝ) < A.k := Nat.cast_pos.mpr A.rank
  calc
    _ ≤ 2 / A.k / A.damping |a| := by gcongr; exact (A.ray_ok a).norm_le
    _ = _ := by unfold damping; field_simp [A.pos.ne', hk.ne', abs_ne_zero.mpr h]; ring

theorem integral_decay {s : ℝ} (hs : 0 < s) (a b : ℝ) :
    (∫ t in a..b, Real.exp (-s * t)) ≤ Real.exp (-s * a) / s := by
  have hd (t : ℝ) : HasDerivAt (fun t => Real.exp (-s * t) / (-s)) (Real.exp (-s * t)) t := by
    refine ((((hasDerivAt_id t).const_mul (-s)).exp).div_const (-s)).congr_deriv ?_
    simp [hs.ne']
  have hi : IntervalIntegrable (fun t => Real.exp (-s * t)) volume a b :=
    (show Continuous (fun t : ℝ => Real.exp (-s * t)) by fun_prop).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi, div_neg, div_neg]
  linarith [div_pos (Real.exp_pos (-s * b)) hs]

end Dulac.Summability.Domain
