module

public import Dulac.Recovery.Winding
public import Mathlib.Analysis.Complex.AbsMax

@[expose] public section

/-!
# A maximum-principle estimate on a winding core

A separate bound of order `β` in the radial variable, with an arbitrarily bad
constant, gives a sharp bound in terms of `Core.gain` with the *supremum*
constant. This replaces the inverse Laplace density in the proof of Lemma 3.3.
-/

noncomputable section

open Set Metric

namespace Dulac.Recovery.Core

variable (d : Core) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def multiplier (β : ℝ) (T : ℂ) : ℂ :=
  Complex.exp ((β : ℂ) * (T - (d.L : ℂ) -
    (d.κ : ℂ) * (Complex.log T - (Real.log d.L : ℂ))))

private lemma norm_multiplier (β : ℝ) (T : ℂ) :
    ‖d.multiplier β T‖ = Real.exp (β * d.gain T) := by
  simp [multiplier, Complex.norm_exp, Complex.mul_re, Complex.log_re, gain]

private lemma differentiableAt_multiplier (β : ℝ) {T : ℂ} (h : d.L ≤ T.re) :
    DifferentiableAt ℂ (d.multiplier β) T := by
  have hlog : DifferentiableAt ℂ Complex.log T :=
    differentiableAt_id.clog (Or.inl (d.Lpos.trans_le h))
  unfold multiplier
  fun_prop

/-- Remove the constant `B` in a radial estimate by the maximum principle. -/
theorem maximum {f : ℂ → E} {M B β : ℝ} (hβ : 0 ≤ β)
    (hf : Differentiable ℂ f) (hM : ∀ T ∈ d.domain, ‖f T‖ ≤ M)
    (hB : ∀ T ∈ d.domain, ‖f T‖ ≤ B * Real.exp (-β * (T.re - d.L)))
    {T : ℂ} (hT : T ∈ d.domain) :
    ‖f T‖ ≤ M * Real.exp (-β * d.gain T) := by
  rcases hβ.eq_or_lt with rfl | hβ
  · simpa using hM T hT
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM T hT)
  rcases hM₀.eq_or_lt with rfl | hM₀
  · simpa using hM T hT
  have hB₀ : 0 < |B| + 1 := by positivity
  let g : ℂ → E := fun z ↦ d.multiplier β z • f z
  have hg (z : ℂ) : ‖g z‖ = ‖f z‖ * Real.exp (β * d.gain z) := by
    simp [g, norm_smul, norm_multiplier, mul_comm]
  let R := Real.exp (Real.log d.L +
    (Real.log (|B| + 1) - Real.log M) / (β * d.κ))
  have hlarge {z : ℂ} (hz : z ∈ d.domain) (hR : R ≤ ‖z‖) : ‖g z‖ ≤ M := by
    have hr' := Real.log_le_log (Real.exp_pos _) hR
    rw [Real.log_exp] at hr'
    have hmul : Real.log (|B| + 1) - Real.log M ≤
        (Real.log ‖z‖ - Real.log d.L) * (β * d.κ) :=
      (div_le_iff₀ (mul_pos hβ d.pos)).mp (by linarith)
    rw [hg]
    calc
      _ ≤ ((|B| + 1) * Real.exp (-β * (z.re - d.L))) * Real.exp (β * d.gain z) :=
        mul_le_mul_of_nonneg_right ((hB z hz).trans <|
          mul_le_mul_of_nonneg_right ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))
            (Real.exp_nonneg _)) (Real.exp_nonneg _)
      _ ≤ M := by
        rw [← Real.exp_log hB₀, ← Real.exp_log hM₀, ← Real.exp_add, ← Real.exp_add,
          Real.exp_le_exp]
        unfold gain
        linarith
  let U := d.domain ∩ ball 0 (max R (‖T‖ + 1))
  have hc : closure U ⊆ closure d.domain := closure_mono inter_subset_left
  have hd (z : ℂ) (hz : z ∈ closure U) : DifferentiableAt ℂ g z :=
    (d.differentiableAt_multiplier β (d.closure_re (hc hz))).smul (hf z)
  have hdc : DiffContOnCl ℂ g U :=
    ⟨fun z hz ↦ (hd z (subset_closure hz)).differentiableWithinAt,
      fun z hz ↦ (hd z hz).continuousAt.continuousWithinAt⟩
  have hbound (z : ℂ) (hz : z ∈ frontier U) : ‖g z‖ ≤ M := by
    have hcl : z ∈ closure d.domain := hc (frontier_subset_closure hz)
    by_cases hu : z ∈ d.domain
    · have hout : z ∉ U := by
        rw [← (show IsOpen U from d.isOpen_domain.inter isOpen_ball).interior_eq]
        exact hz.2
      have hnorm : max R (‖T‖ + 1) ≤ ‖z‖ := by
        by_contra! hj
        exact hout ⟨hu, mem_ball_zero_iff.mpr hj⟩
      exact hlarge hu ((le_max_left _ _).trans hnorm)
    · have hn := d.gain_nonpos_of_not_mem (d.closure_re hcl) hu
      have he : Real.exp (β * d.gain z) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ.le hn)
      rw [hg]
      refine (mul_le_of_le_one_right (norm_nonneg _) he).trans ?_
      exact closure_minimal hM (isClosed_le hf.continuous.norm continuous_const) hcl
  have ht' : T ∈ U := ⟨hT, mem_ball_zero_iff.mpr
    ((lt_add_one _).trans_le (le_max_right _ _))⟩
  have hb := Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball.subset (show U ⊆ _ from inter_subset_right)) hdc hbound (subset_closure ht')
  rw [hg] at hb
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr hb

end Dulac.Recovery.Core
