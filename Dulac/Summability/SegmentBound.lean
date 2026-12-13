module

public import Dulac.Summability.Segment
public import Dulac.Summability.Decay

@[expose] public section

/-!
# Uniform estimate for an integrated segment

Integrating the exponential majorant gives an inverse eigenvalue
factor, uniformly in the segment and the source grade.
-/

noncomputable section

open Filter Topology MeasureTheory Set

namespace Dulac.Summability

theorem Piece.nonneg {A : Domain} {i : ℕ} (p : Piece (A.dom i)) : 0 ≤ p.bound :=
  (norm_nonneg _).trans (p.norm_le _ (Or.inr (A.zero_mem_disk i)))

namespace Domain

variable (A : Domain) {a : ℝ} (ha : a ≠ 0) {i : ℕ} (p : Piece (A.dom i)) (j : ℕ)

theorem norm_integrand {x : ℂ} {t : ℝ} (h : A.flow (A.ray a) x t ∈ A.dom i) :
    ‖A.integrand (A.ray a) a p.f x t‖ ≤ Real.exp (-A.damping |a| * t) * p.bound := by
  rw [integrand, norm_mul, norm_weight]
  exact mul_le_mul_of_nonneg_left (p.norm_le _ h) (Real.exp_pos _).le

include ha in
theorem norm_segment {x : ℂ} (hx : x ∈ A.dom (i + j + 1)) :
    ‖A.segment (A.ray a) a p.f j x‖ ≤ (4 / A.a / |a|) * (Real.exp (-A.damping |a|)) ^ j * p.bound := by
  let s := A.damping |a|
  have hs : 0 < s := A.damping_pos (abs_pos.mpr ha)
  have hg : IntervalIntegrable (fun t => Real.exp (-s * t) * p.bound) volume (j : ℝ) (j + 1) :=
    (show Continuous (fun t : ℝ => Real.exp (-s * t) * p.bound) by fun_prop).intervalIntegrable _ _
  have hb : ‖∫ t in (j : ℝ)..j + 1, A.integrand (A.ray a) a p.f x t‖ ≤
      ∫ t in (j : ℝ)..j + 1, Real.exp (-s * t) * p.bound := by
    refine intervalIntegral.norm_integral_le_of_norm_le (lt_add_one _).le (Eventually.of_forall ?_) hg
    intro t ht
    exact A.norm_integrand p (A.dom_flow (A.ray_ok a) hx ((Nat.cast_nonneg _).trans ht.1.le) ht.2).2
  rw [intervalIntegral.integral_mul_const] at hb
  have hb' := hb.trans (mul_le_mul_of_nonneg_right (integral_decay hs j (j + 1)) p.nonneg)
  rw [mul_comm (-s) (j : ℝ), Real.exp_nat_mul] at hb'
  rw [segment, norm_mul]
  refine (mul_le_mul_of_nonneg_left hb' (norm_nonneg _)).trans ?_
  calc
    _ = (‖A.ray a / A.k‖ / s) * Real.exp (-s) ^ j * p.bound := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (A.norm_ray_ratio ha)
      (pow_nonneg (Real.exp_pos _).le _)) p.nonneg

def segmentPiece : Piece (A.dom (i + j + 1)) where
  f := A.segment (A.ray a) a p.f j
  diff _ hx := (A.segment_equation (A.ray_ok a) a p j hx).1.differentiableWithinAt
  bound := (4 / A.a / |a|) * (Real.exp (-A.damping |a|)) ^ j * p.bound
  norm_le _ hx := A.norm_segment ha p j hx

include ha in
theorem endpoint_limit {x : ℂ} (hx : x ∈ A.common) :
    Tendsto (fun j : ℕ => A.integrand (A.ray a) a p.f x j) atTop (𝓝 0) := by
  have hs := A.damping_pos (abs_pos.mpr ha)
  have he : Real.exp (-A.damping |a|) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs)
  apply squeeze_zero_norm (a := fun j : ℕ => Real.exp (-A.damping |a|) ^ j * p.bound)
  · intro j
    have h := A.norm_integrand p (Or.inl (A.common_flow (A.ray_ok a) hx (Nat.cast_nonneg j)).2)
    simpa only [Complex.ofReal_natCast, ← Real.exp_nat_mul, mul_comm (j : ℝ)] using h
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le he).mul_const p.bound

end Domain
end Dulac.Summability
