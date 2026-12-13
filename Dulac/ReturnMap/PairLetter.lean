module

public import Dulac.ReturnMap.PowerLetter

@[expose] public section

/-! # Leading rates of a paired saddle-node passage -/

namespace Dulac.ReturnMap

open Filter Set Function Dulac.Algebra
open scoped Topology

noncomputable section

variable {f g : Map}

theorem Action.scaled (A : Action) {t : ℝ} (ht : 0 < t) :
    t^A.k * A.run t =
      A.a + (∑ i, A.low i * t^(A.k-i.val)) - A.μ * (t^A.k * Real.log t) := by
  have he (i : Fin A.k) : t^A.k * (A.low i / t^i.val) = A.low i * t^(A.k-i.val) := by
    rw [pow_sub₀ t ht.ne' i.isLt.le,div_eq_mul_inv]
    ring
  rw [run, mul_sub, mul_add, mul_div_cancel₀ _ (pow_ne_zero _ ht.ne'),Finset.mul_sum]
  simp only [he]
  ring

theorem Action.pow_tends (A : Action) : Tendsto (fun t : ℝ => t^A.k) right right := by
  simpa only [Real.rpow_natCast] using rpow_right (show (0 : ℝ) < A.k by exact_mod_cast A.rank)

theorem Action.scaled_tends (A : Action) :
    Tendsto (fun t : ℝ => t^A.k * A.run t) right (𝓝 A.a) := by
  have h (i : Fin A.k) : Tendsto (fun t : ℝ => A.low i * t^(A.k-i.val)) right (𝓝 0) := by
    have ht : Tendsto id right (𝓝 (0 : ℝ)) := tendsto_id.mono_right nhdsWithin_le_nhds
    simpa [zero_pow (Nat.sub_ne_zero_of_lt i.isLt)] using (ht.pow (A.k-i.val)).const_mul (A.low i)
  have hl := pow_log_zero (show (0 : ℝ) < A.k by exact_mod_cast A.rank)
  have ha := ((tendsto_finsetSum Finset.univ (fun i _ => h i)).const_add A.a).sub (hl.const_mul A.μ)
  simp only [Finset.sum_const_zero,add_zero,mul_zero,sub_zero,Real.rpow_natCast] at ha
  exact ha.congr' (eventually_mem_nhdsWithin.mono fun t ht => (A.scaled ht).symm)

theorem Action.top (A : Action) : Tendsto A.run right atTop := by
  have h := Tendsto.pos_mul_atTop A.lead A.scaled_tends (tendsto_inv_nhdsGT_zero.comp A.pow_tends)
  refine h.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  change t^A.k * A.run t * (t^A.k)⁻¹ = _
  rw [mul_comm (t^A.k),mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ ht.ne'),mul_one]

def Action.tag (A : Action) (s : ℝ) := Real.exp (-A.run s)

theorem Action.tag_tends (A : Action) : Tendsto A.tag right (𝓝 0) :=
  (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp A.top

namespace Paired

variable (P : Paired f)

def coeff (t : ℝ) := P.C (fun _ => t)

def arg (s : ℝ) := (P.A.tag s : ℂ) * P.coeff s

theorem coeff_limit : Tendsto P.coeff right (𝓝 (P.c : ℂ)) := P.cval.comp single_right

theorem arg_limit : Tendsto P.arg right (𝓝 0) := by
  have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp P.A.tag_tends).mul P.coeff_limit
  unfold arg
  simpa only [Complex.ofReal_zero,zero_mul,comp_apply] using h

theorem pair_eq : ∀ᶠ s in right, ((f s / P.A.tag s : ℝ) : ℂ) = P.coeff s * P.H (P.arg s) := by
  filter_upwards [P.eqn] with t ht
  have hn : (P.A.tag t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  rw [Complex.ofReal_div,ht]
  change (((P.A.tag t : ℂ) * P.coeff t) * P.H (P.arg t)) / _ = _
  rw [mul_assoc,mul_div_cancel_left₀ _ hn]

theorem unit_limit : Tendsto (fun t => f t / P.A.tag t) right (𝓝 (P.c*P.d)) := by
  have h := P.coeff_limit.mul (P.ha.continuousAt.tendsto.comp P.arg_limit)
  rw [P.dval,← Complex.ofReal_mul] at h
  exact Complex.continuous_re.continuousAt.tendsto.comp (h.congr' (P.pair_eq.mono fun _ he => he.symm))

theorem log_unit : Tendsto (fun t => Real.log (f t) + P.A.run t) right (𝓝 (Real.log (P.c*P.d))) := by
  have hc := mul_pos P.cp P.dp
  refine (P.unit_limit.log hc.ne').congr' ?_
  filter_upwards [P.unit_limit.eventually (lt_mem_nhds hc)] with t ht
  have hf : f t ≠ 0 := by intro h; simp [h] at ht
  rw [Action.tag,Real.log_div hf (Real.exp_ne_zero _), Real.log_exp,sub_neg_eq_add]

theorem lead : Tendsto (fun x => level 1 (f x) * x ^ (P.A.k : ℝ)) right (𝓝 P.A.a) := by
  have h := P.A.scaled_tends.sub ((P.A.pow_tends.mono_right nhdsWithin_le_nhds).mul P.log_unit)
  simp only [zero_mul,sub_zero] at h
  refine h.congr' (.of_forall fun t => ?_)
  simp only [Real.rpow_natCast,level_one]
  ring

def letter (i : IncreasingGerm f) : Letter :=
  .contracting i P.A.lead (by exact_mod_cast P.A.rank) P.lead

theorem admissible (i : IncreasingGerm f) : Admissible (P.letter i) := .contracting _ rfl P

theorem admissible_inverse (i : IncreasingGerm f) (j : IncreasingGerm g)
    (h : ∀ᶠ t in right, f (g t) = t) : Admissible ((P.letter i).inverse j h) :=
  .expanding _ rfl _ P h

end Paired
end
end Dulac.ReturnMap
