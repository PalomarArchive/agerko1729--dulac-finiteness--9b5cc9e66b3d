module

public import Dulac.Scales.Base
public import Dulac.Algebra.Implicit
public import Dulac.ReturnMap.LateralLog

@[expose] public section

/-! # The independent scalar equation for an inverse passage (6.33) -/

namespace Dulac.Scales

open Dulac.Algebra Dulac.ReturnMap Filter Function
open scoped Topology

noncomputable section

variable {n : ℕ} {M D : Point n → ℂ} {R : Point n → ℂ → ℂ}

def equation (A : Action) (M D : Point n → ℂ) (R : Point n → ℂ → ℂ) (x : Point n) (z : ℂ) :=
  (A.a : ℂ) - D x * (1+z)^A.k + M x * R x z

theorem equation_param (A : Action) (hm : InChamber M) (hd : InChamber D) (hr : InParam R) :
    InParam (equation A M D R) :=
  ((InParam.lift (InChamber.const (A.a : ℂ))).sub
    ((InParam.lift hd).mul (InParam.analytic ((analyticAt_const.add analyticAt_id).pow _)))).add
    ((InParam.lift hm).mul hr)

/-- The whole remainder has a small prefactor, so neither its constant
nor its parameter derivative contributes to the limiting jet. -/
theorem equation_implicit (A : Action) (hm : InChamber M) (hd : InChamber D) (hr : InParam R)
    (hm₀ : Tendsto M (orthant n) (𝓝 0)) (hd₀ : Tendsto D (orthant n) (𝓝 (A.a : ℂ))) :
    ∃ y, InChamber y ∧ ∀ᶠ p in joint n, equation A M D R p.1 p.2 = 0 → p.2 = y p.1 := by
  have h₀ : Tendsto (fun x => equation A M D R x 0) (orthant n) (𝓝 0) := by
    simpa [equation] using (hd₀.const_sub (A.a : ℂ)).add (hm₀.mul hr.zero.tendsto_constant)
  have hder : HasDerivAt (fun z : ℂ => (1+z)^A.k) A.k 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_add 1).fun_pow A.k
  have h₁ : Tendsto (fun x => deriv (equation A M D R x) 0) (orthant n) (𝓝 (-((A.a : ℂ)*A.k))) := by
    have ht := (hd₀.mul_const (A.k : ℂ)).neg.add (hm₀.mul hr.derivative.tendsto_constant)
    simp only [zero_mul,add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hr.differentiable] with x hx
    exact (((hder.const_mul (D x)).const_sub (A.a : ℂ)).add
      (hx.hasDerivAt.const_mul (M x))).deriv.symm
  have hn : -((A.a : ℂ)*A.k) ≠ 0 := neg_ne_zero.mpr
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr A.lead.ne') (Nat.cast_ne_zero.mpr A.rank.ne'))
  obtain ⟨y,hy,_,he⟩ := (equation_param A hm hd hr).implicit h₀ h₁ hn
  exact ⟨y,hy,he.mono fun _ he => he.mp⟩

def rest (A : Action) (m z w : ℂ) :=
  (∑ i, (A.low i : ℂ) * m^(A.k-i.val-1) * (1+z)^(A.k-i.val)) -
    m^(A.k-1) * (1+z)^A.k * ((A.μ : ℂ) * Complex.log (1+z) + w)

theorem rest_param (A : Action) (hm : InChamber M) (hr : InParam R) :
    InParam (fun x z => rest A (M x) z (R x z)) := by
  have hc (c : ℝ) : InParam (fun (_ : Point n) (_ : ℂ) => (c : ℂ)) :=
    InParam.lift (InChamber.const _)
  have hp (k : ℕ) : InParam (fun (x : Point n) (_ : ℂ) => M x^k) :=
    InParam.lift (hm.analytic_comp (analyticAt_id.pow k))
  have h₁ : AnalyticAt ℂ (fun z : ℂ => 1+z) 0 := analyticAt_const.add analyticAt_id
  have hd (k : ℕ) : InParam (fun (_ : Point n) (z : ℂ) => (1+z)^k) :=
    InParam.analytic (h₁.pow k)
  have hl : InParam (fun (_ : Point n) (z : ℂ) => Complex.log (1+z)) :=
    InParam.analytic ((analyticAt_clog (show (1 : ℂ) ∈ Complex.slitPlane from .inl one_pos)).comp_of_eq
      h₁ (by simp))
  exact (InParam.sum Finset.univ (fun (i : Fin A.k) _ =>
    ((hc (A.low i)).mul (hp _)).mul (hd _))).sub
    (((hp _).mul (hd _)).mul (((hc A.μ).mul hl).add hr))

/-- Identity after evaluation of the normalized equation at *real*
input and output values. -/
theorem equation_real (A : Action) {m v u : ℝ} (hm : 0 < m) (hv : 0 < v) :
    let z : ℂ := (v/m-1 : ℝ)
    let d : ℂ := (m^A.k * (A.μ * Real.log m - Real.log u) : ℝ)
    let w : ℂ := (Real.log u + A.run v : ℝ)
    (A.a : ℂ) - d * (1+z)^A.k + m * rest A m z w = 0 := by
  let b := v / m
  have hb : 0 < b := div_pos hv hm
  have he : m * b = v := mul_div_cancel₀ _ hm.ne'
  have hp (k : ℕ) (hk : 0 < k) : m * m^(k-1) * b^k = v^k := by
    rw [← pow_succ',Nat.sub_add_cancel hk,← mul_pow,he]
  have hh : m * (∑ i, A.low i * m^(A.k-i.val-1) * b^(A.k-i.val)) =
      ∑ i, A.low i * v^(A.k-i.val) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hp _ (Nat.sub_pos_of_lt i.isLt)]
    ring
  have hv' := A.scaled hv
  have hlog : Real.log b = Real.log v - Real.log m := Real.log_div hv.ne' hm.ne'
  have h : A.a - (m^A.k * (A.μ * Real.log m - Real.log u)) * b^A.k +
      m * ((∑ i, A.low i * m^(A.k-i.val-1)*b^(A.k-i.val)) -
        m^(A.k-1)*b^A.k*(A.μ*Real.log b + (Real.log u + A.run v))) = 0 := by
    rw [mul_sub m,hh,← mul_assoc m,← mul_assoc m,hp _ A.rank,mul_right_comm (m^A.k),
      ← mul_pow,he,hlog]
    linear_combination -hv'
  dsimp only
  have he' : 1 + ((v/m-1 : ℝ) : ℂ) = (b : ℂ) := by simp [b]
  simp only [rest,he',← Complex.ofReal_log hb.le]
  exact_mod_cast h

end
end Dulac.Scales
