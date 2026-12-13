module

public import Dulac.SaddleNode.Fiber
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-! # Integration of the polynomial part of the prepared field -/

open Filter Set Function Dulac.Saddle Dulac.Saddle.Axis
open scoped Topology ContDiff

noncomputable section
namespace Dulac.SaddleNode

variable {F : Point → Point} {l : ℝ}

open ReturnMap

variable {k : ℕ} {P : Polynomial ℝ}

private def term (k : ℕ) (P : Polynomial ℝ) (i : ℕ) (t : ℝ) :=
  if i = 0 then P.coeff k * Real.log t else (-P.coeff (k-i) / (i:ℝ)) / t^i

private lemma term_deriv {i : ℕ} (hi : i ≤ k) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (term k P i) (P.coeff (k-i) * t^(k-i) / t^(k+1)) t := by
  cases i with
  | zero =>
    change HasDerivAt (fun t => P.coeff k * Real.log t) _ t
    convert (Real.hasDerivAt_log ht.ne').const_mul (P.coeff k) using 1
    simp only [Nat.sub_zero,pow_succ]; field_simp
  | succ i =>
    have hd := (hasDerivAt_const t (-P.coeff (k-(i+1)) / ((i+1:ℕ):ℝ))).div
      ((hasDerivAt_id t).pow (i+1)) (pow_ne_zero _ ht.ne')
    change HasDerivAt (term k P (i+1)) _ t at hd
    apply hd.congr_deriv
    simp only [Pi.pow_apply,id_eq,zero_mul,zero_sub,Nat.add_sub_cancel,mul_one,
      pow_sub₀ _ ht.ne' hi,pow_succ]
    field_simp

theorem exists_action (hk : 0 < k) (hP : P.natDegree ≤ k) (h₀ : P.eval 0 < 0) :
    ∃ A : Action, ∀ t : ℝ, 0 < t →
      HasDerivAt A.run (P.eval t / t^(k+1)) t := by
  let a := -P.coeff 0 / (k:ℝ)
  have ha : 0 < a := div_pos (by simpa [Polynomial.coeff_zero_eq_eval_zero] using h₀)
    (by exact_mod_cast hk)
  let A : Action := ⟨k,hk,a,ha,fun i => -P.coeff (k-i.val) / (i.val:ℝ),-P.coeff k⟩
  have he : A.run = fun t => ∑ i ∈ Finset.range (k+1), term k P i t := by
    funext t
    let u := fun i : ℕ => (-P.coeff (k-i) / (i:ℝ)) / t^i
    have hh (i : ℕ) : term k P i t = u i + (if i = 0 then P.coeff k * Real.log t else 0) := by
      by_cases hi : i = 0 <;> simp [term,u,hi]
    change a/t^k + (∑ i : Fin k, u i.val) - -P.coeff k * Real.log t = _
    simp_rw [hh]
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (Finset.mem_range.mpr (by omega)),
      Finset.sum_range_succ,Fin.sum_univ_eq_sum_range]
    simp only [u,a,Nat.sub_self]
    ring
  refine ⟨A,fun t ht => ?_⟩
  rw [he]
  apply (HasDerivAt.fun_sum (u := Finset.range (k+1)) (fun i hi =>
    term_deriv (P := P) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) ht)).congr_deriv
  rw [←Finset.sum_div,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  congr 1
  simpa using Finset.sum_range_reflect (fun i => P.coeff i * t^i) (k+1)

lemma analytic_tag (A : Action) {t : ℝ} (ht : 0 < t) : AnalyticAt ℝ A.tag t := by
  have h (a : ℝ) (k : ℕ) : AnalyticAt ℝ (fun x => a / x^k) t :=
    analyticAt_const.div (analyticAt_id.pow k) (pow_ne_zero _ ht.ne')
  have hs : AnalyticAt ℝ (fun x => ∑ i, A.low i / x^i.val) t :=
    Finset.analyticAt_fun_sum _ (fun i _ => h _ _)
  exact (((h _ _).add hs).sub (analyticAt_const.mul (analyticAt_log ht))).neg.rexp'

end Dulac.SaddleNode
