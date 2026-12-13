module

public import Dulac.Saddle.DulacBlocks
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-! # Imaginary time for the rational saddle -/

open Filter Set Function Dulac.Saddle Dulac.Saddle.Axis
open scoped Topology ContDiff

noncomputable section
namespace Dulac.Periodic

abbrev Z := ℂ × ℂ

def embed (p : Point) : Z := (p.1,p.2)

def period (ρ : Finite.Rational) : ℝ := 2 * Real.pi * ρ.q

lemma period_pos (ρ : Finite.Rational) : 0 < period ρ :=
  mul_pos (mul_pos zero_lt_two Real.pi_pos) (Nat.cast_pos.mpr ρ.qp)

lemma period_exp (ρ : Finite.Rational) : Complex.exp ((period ρ : ℂ) * Complex.I) = 1 := by
  convert Complex.exp_nat_mul_two_pi_mul_I ρ.q using 2
  unfold period
  push_cast
  ring

lemma period_exp_slope (ρ : Finite.Rational) :
    Complex.exp ((ρ.val : ℂ) * period ρ * Complex.I) = 1 := by
  convert Complex.exp_nat_mul_two_pi_mul_I ρ.p using 2
  unfold period Finite.Rational.val
  push_cast
  have hn : (ρ.q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ρ.qp.ne'
  field_simp

/-- Trivial monodromy for any analytic continuation of the small
initial conditions through the specified imaginary time interval. -/
def Closes (F : Z → Z) (T : ℝ) : Prop :=
  ∀ ψ : Z × ℝ → Z, (∀ t ∈ Icc 0 T, ψ (0,t) = 0 ∧ AnalyticAt ℝ ψ (0,t)) →
    (∀ᶠ z in 𝓝 0, ψ (z,0) = z ∧ ∀ t ∈ Icc 0 T,
      HasDerivAt (fun u => ψ (z,u)) (Complex.I • F (ψ (z,t))) t) →
    ∀ᶠ z in 𝓝 0, ψ (z,T) = z

end Dulac.Periodic
