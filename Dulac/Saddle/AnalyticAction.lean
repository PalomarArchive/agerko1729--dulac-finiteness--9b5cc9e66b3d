module

public import Dulac.Saddle.Laurent
public import Dulac.Saddle.ResonantIntegral
public import Dulac.Saddle.Taylor

@[expose] public section

/-!
# From an analytic resonant block to the scalar integral

A single small dilation gives summable coefficients for both
series on the full unit square. The logarithmic residue is
unchanged by dilation of the resonant monomial.
-/

namespace Dulac.Saddle.Resonance

open Set Filter Axis
open scoped Topology

noncomputable section

theorem term_dilation (m n : ℕ) (r : ℝ) (z : Point) :
    Finite.term m n (r • z) = r^(m+n) * Finite.term m n z := by
  change (r*z.1)^m * (r*z.2)^n = r^(m+n) * (z.1^m * z.2^n)
  rw [mul_pow,mul_pow,pow_add,mul_mul_mul_comm]

private theorem scaled_data {g : Point → ℝ} (hg : AnalyticAt ℝ g 0) :
    ∃ R > 0, ∀ r : ℝ, 0 < r → r < R → ∀ u : ℝ, ∃ c : Pair → ℝ,
      Summable (fun i => |c i|) ∧ ∀ z : Point, ‖z‖ ≤ 1 → evaluate c z = u*g (r • z) := by
  obtain ⟨R,hR,c,hc,he⟩ := Taylor.analytic_series hg
  refine ⟨R,hR,fun r hr hr' u => ?_⟩
  let C := fun i : Pair => u * (c i * r^(i.1+i.2))
  refine ⟨C,?_,fun z hz => ?_⟩
  · apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _ (hc.mul_left |u|)
    intro i
    simp only [C,abs_mul,abs_pow,abs_of_pos hr]
    gcongr
  have h : ‖r • z‖ ≤ R := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le hz).trans hr'.le
  have hs := (he _ h).mul_left u
  rw [← hs.tsum_eq]
  apply tsum_congr
  intro i
  change C i * Finite.term i.1 i.2 z = u * (c i * Finite.term i.1 i.2 (r • z))
  simp [term_dilation,C,mul_assoc]

theorem action_of_analytic (ρ : Finite.Rational) (k : ℕ) (hk : 0 < k)
    (b : ℝ → ℝ) (hb : AnalyticAt ℝ b 0) (h₀ : b 0 ≠ 0)
    (f : Point → ℝ) (hf : AnalyticAt ℝ f 0) :
    ∃ R > 0, ∀ r : ℝ, 0 < r → r < R → ∃ (P : Problem) (B : Action P),
      P.ρ = ρ ∧ P.k = k ∧ ∀ z : Point, ‖z‖ ≤ 1 →
        B.b z = (r^(ρ.p+ρ.q))^k *
          (b (Channel.base ρ (r • z)) + Channel.base ρ (r • z)^(k+1) * f (r • z)) := by
  obtain ⟨a,μ,s,c,ha,ha₀,hs,hc,hid⟩ := laurent_data ρ k b f hk hb h₀ hf
  obtain ⟨R₁,h₁,hsrc⟩ := scaled_data hs
  obtain ⟨R₂,h₂,hcou⟩ := scaled_data hc
  obtain ⟨R₃,h₃,hdata⟩ := Metric.eventually_nhds_iff.mp
    ((coefficient_analytic ρ k b f hb hf).eventually_analyticAt.and hid)
  refine ⟨min R₁ (min R₂ R₃),by positivity,fun r hr hr' => ?_⟩
  simp only [lt_min_iff] at hr'
  let u := r^(ρ.p+ρ.q)
  have hu : u^k ≠ 0 := (pow_pos (pow_pos hr _) _).ne'
  obtain ⟨S,hS,heS⟩ := hsrc r hr hr'.1 u
  obtain ⟨C,hC,heC⟩ := hcou r hr hr'.2.1 u
  let P : Problem := ⟨ρ,k,hk,u^k*b 0,mul_ne_zero hu h₀,S,C,hS,hC⟩
  let U := fun z : Point => coefficient ρ k b f (r • z)
  let A := fun x : ℝ => a (u*x) / u^k
  have hA (x : ℝ) : AnalyticAt ℝ A x :=
    ((ha _).comp_of_eq (analyticAt_const.mul analyticAt_id) rfl).div analyticAt_const hu
  have hA' (x : ℝ) : deriv A x = deriv a (u*x) * u / u^k := by
    have h := ((ha (u*x)).differentiableAt.hasDerivAt.comp x ((hasDerivAt_id' x).const_mul u)).div_const (u^k)
    simpa only [A,Function.comp_apply,mul_one] using h.deriv
  have hsmall (z : Point) (hz : ‖z‖ ≤ 1) : dist (r • z) 0 < R₃ := by
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le hz).trans_lt hr'.2.2
  have he (z : Point) (hz : ‖z‖ ≤ 1) : let w := u * P.w z
      b 0 = U z*(1-w*c (r • z)) ∧
        1 + ρ.q*U z*(w*deriv a w-k*a w + μ*w^k + w^(k+1)*s (r • z)) = 0 := by
    have h := (hdata (hsmall z hz)).2
    rwa [show Channel.base ρ (r • z) = u * P.w z from term_dilation ..] at h
  have hscale (x : ℝ) : u^k*(x*deriv A x-k*A x+μ*x^k) =
      u*x*deriv a (u*x)-k*a (u*x)+μ*(u*x)^k := by
    rw [hA',show A x = a (u*x)/u^k from rfl,mul_pow]
    field_simp
  let B : Action P := {
    b := fun z => u^k*U z
    analytic := fun z hz => analyticAt_const.mul
      ((hdata (hsmall z hz)).1.comp_of_eq (analyticAt_id.const_smul (c := r)) rfl)
    a := A
    ha := hA
    h₀ := by simpa only [A,mul_zero] using div_ne_zero ha₀ hu
    μ := μ
    couple := by
      intro z hz
      change u^k*b 0 = u^k*U z*(1-P.w z*evaluate C z)
      rw [heC z hz,(he z hz).1]
      ring
    identity := by
      intro z hz
      change 1 + ρ.q*(u^k*U z)*(P.w z*deriv A (P.w z)-k*A (P.w z) + μ*(P.w z)^k +
        (P.w z)^(k+1)*evaluate S z) = 0
      rw [heS z hz]
      linear_combination (he z hz).2 + ρ.q*U z*hscale (P.w z) }
  exact ⟨P,B,rfl,rfl,fun _ _ => rfl⟩

end
end Dulac.Saddle.Resonance
