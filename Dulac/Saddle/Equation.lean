module

public import Dulac.Saddle.Integration
public import Dulac.Recovery.Growth

@[expose] public section

/-!
# Uniform estimates for the prepared passage equation
-/

noncomputable section

open Set Dulac.Recovery

namespace Dulac.Saddle

/-- A single majorant for both the equation and its Lipschitz estimate. -/
def majorant (c : Index → ℝ) (δ : ℝ) (i : Index) :=
  |c i| * (i.2+2:ℕ) * (1+δ)^(i.2+2)

/-- Taylor data after the two axes have been normalized and the sections
rescaled, equations (5.4)–(5.6). -/
structure Prepared where
  c : Index → ℝ
  δ : ℝ
  pos : 0 < δ
  small : δ < 1
  converges : Summable (majorant c δ)

namespace Prepared

variable (h : Prepared) (ρ : Ratio) {d : Core} (hd : 1 ≤ d.κ * ρ.lower)

/-- The actual perturbation in the prepared vector field. -/
def perturb (x y : ℝ) : ℝ := ∑' i, h.c i * x^(i.1+1) * y^(i.2+1)

def budget : ℝ := ∑' i, majorant h.c h.δ i

lemma majorant_nonneg (i : Index) : 0 ≤ majorant h.c h.δ i := by
  have := h.pos
  unfold majorant
  positivity

lemma budget_nonneg : 0 ≤ h.budget := tsum_nonneg h.majorant_nonneg

lemma exists_core : ∃ d : Core, d.κ = 1/ρ.lower ∧ size ρ d * h.budget ≤ h.δ/2 := by
  have hk : 0 < 1/ρ.lower := one_div_pos.mpr ρ.lower_pos
  obtain ⟨L,hL,hb⟩ :=
    ((Filter.eventually_gt_atTop (1/ρ.lower)).and
      (dominates_linear ρ.lower_pos (2*ρ.val*h.budget/h.δ) 0)).exists
  refine ⟨⟨L,_,hk,hL⟩,rfl,?_⟩
  change ρ.val*(Real.exp (-ρ.lower*L)*L)*h.budget ≤ h.δ/2
  rw [add_zero,div_mul_eq_mul_div,div_le_iff₀ h.pos] at hb
  rw [neg_mul,Real.exp_neg]
  have hj := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (Real.exp_nonneg (ρ.lower*L)))
  rw [← mul_assoc (Real.exp _)⁻¹ (Real.exp _),inv_mul_cancel₀ (Real.exp_ne_zero _),one_mul] at hj
  linarith

lemma one_norm : ‖(1 : Functions d)‖ ≤ 1 := by
  apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
  intro z
  change ‖(1:ℂ)‖ ≤ 1
  simp

lemma one_add_norm {v : Functions d} (hv : ‖v‖ ≤ h.δ) : ‖1+v‖ ≤ 1+h.δ :=
  (norm_add_le _ _).trans (add_le_add one_norm hv)

lemma power_norm {v : Functions d} (hv : ‖v‖ ≤ h.δ) (n : ℕ) :
    ‖(1+v)^n‖ ≤ (1+h.δ)^n := by
  induction n with
  | zero => simpa using (one_norm (d := d))
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul ih (h.one_add_norm hv) (norm_nonneg _)
      ((norm_nonneg _).trans ih))

lemma power_lip {v w : Functions d} (hv : ‖v‖ ≤ h.δ) (hw : ‖w‖ ≤ h.δ) (n : ℕ) :
    ‖(1+v)^n-(1+w)^n‖ ≤ n*(1+h.δ)^n*‖v-w‖ := by
  have hp : 1 ≤ 1+h.δ := le_add_of_nonneg_right h.pos.le
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,pow_succ,Nat.cast_succ,
      show (1+v)^n*(1+v) - (1+w)^n*(1+w) =
        ((1+v)^n-(1+w)^n)*(1+v) + (1+w)^n*(v-w) by ring]
    refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
    have hm := mul_le_mul ih (h.one_add_norm hv) (norm_nonneg _) ((norm_nonneg _).trans ih)
    have hpow := (h.power_norm hw n).trans
      (le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hp) _) hp)
    linarith [mul_le_mul_of_nonneg_right hpow (norm_nonneg (v-w))]

/-- The term of the differential equation labelled by `(i.1+1, i.2+1)`. -/
def term (v : Functions d) (i : Index) : Functions d :=
  h.c i • (factor ρ hd i * (1+v)^(i.2+2))

lemma term_bound {v : Functions d} (hv : ‖v‖ ≤ h.δ) (i : Index) :
    ‖h.term ρ hd v i‖ ≤ size ρ d * majorant h.c h.δ i := by
  have ht := (norm_mul_le (factor ρ hd i) ((1+v)^(i.2+2))).trans
    (mul_le_mul (norm_factor ρ hd i) (h.power_norm hv _) (norm_nonneg _) (size_pos ρ d).le)
  have hn : 1 ≤ ((i.2+2:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ i.2+2 by omega)
  have hδ := h.pos
  rw [term,norm_smul,Real.norm_eq_abs,majorant]
  have hp := mul_le_mul_of_nonneg_left ht (abs_nonneg (h.c i))
  refine hp.trans ?_
  have hh := le_mul_of_one_le_right
    (show 0 ≤ |h.c i| * (size ρ d * (1+h.δ)^(i.2+2)) from (by have := size_pos ρ d; positivity)) hn
  convert hh using 1; ring

lemma term_lip {v w : Functions d} (hv : ‖v‖ ≤ h.δ) (hw : ‖w‖ ≤ h.δ) (i : Index) :
    ‖h.term ρ hd v i - h.term ρ hd w i‖ ≤ size ρ d * majorant h.c h.δ i * ‖v-w‖ := by
  rw [term,term,← smul_sub,← mul_sub,norm_smul,Real.norm_eq_abs,majorant]
  have ht := (norm_mul_le (factor ρ hd i) ((1+v)^(i.2+2)-(1+w)^(i.2+2))).trans
    (mul_le_mul (norm_factor ρ hd i) (h.power_lip hv hw _) (norm_nonneg _) (size_pos ρ d).le)
  exact (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans_eq (by ring)

lemma summable_norm {v : Functions d} (hv : ‖v‖ ≤ h.δ) :
    Summable (fun i ↦ ‖h.term ρ hd v i‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (h.term_bound ρ hd hv)
    (h.converges.mul_left _)

/-- The nonlinear right-hand side before integration. -/
def rhs (v : Functions d) := ∑' i, h.term ρ hd v i

lemma rhs_bound {v : Functions d} (hv : ‖v‖ ≤ h.δ) :
    ‖h.rhs ρ hd v‖ ≤ size ρ d * h.budget := by
  have H := h.summable_norm ρ hd hv
  rw [budget,← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm H).trans
    (H.tsum_le_tsum (h.term_bound ρ hd hv) (h.converges.mul_left _))

lemma rhs_lip {v w : Functions d} (hv : ‖v‖ ≤ h.δ) (hw : ‖w‖ ≤ h.δ) :
    ‖h.rhs ρ hd v - h.rhs ρ hd w‖ ≤ size ρ d * h.budget * ‖v-w‖ := by
  have hm := (h.converges.mul_left (size ρ d)).mul_right ‖v-w‖
  have H := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (h.term_lip ρ hd hv hw) hm
  rw [rhs,rhs,← (h.summable_norm ρ hd hv).of_norm.tsum_sub (h.summable_norm ρ hd hw).of_norm,
    budget,← tsum_mul_left,← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm H).trans (H.tsum_le_tsum (h.term_lip ρ hd hv hw) hm)

end Prepared
end Dulac.Saddle
