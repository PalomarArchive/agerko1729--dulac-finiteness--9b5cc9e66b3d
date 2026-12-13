module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

namespace Dulac.Palomar

/-- A nonstationary periodic orbit of the field with components P and Q.
All periods and solution times are real. Only the orbit image is counted. -/
def orbit (P Q : MvPolynomial (Fin 2) ℝ) (S : Set (ℝ × ℝ)) : Prop :=
  ∃ γ : ℝ → ℝ × ℝ,
    (∀ t, HasDerivAt γ
      (MvPolynomial.eval ![(γ t).1, (γ t).2] P, MvPolynomial.eval ![(γ t).1, (γ t).2] Q) t) ∧
    (∃ T : ℝ, 0 < T ∧ ∀ t, γ (t + T) = γ t) ∧
    (∃ a b : ℝ, γ a ≠ γ b) ∧ Set.range γ = S

/-- Each fixed polynomial vector field on the real plane has only finitely many
isolated periodic orbits. Isolation requires a neighbourhood containing no
other whole nonstationary periodic orbit. -/
def Claim : Prop :=
  ∀ P Q : MvPolynomial (Fin 2) ℝ,
    {S : Set (ℝ × ℝ) | orbit P Q S ∧
      ∃ U : Set (ℝ × ℝ), IsOpen U ∧ S ⊆ U ∧
        ∀ S', orbit P Q S' → S' ⊆ U → S' = S}.Finite

/-- Every real polynomial vector field in the plane has finitely many limit cycles. -/
theorem finiteness : Claim := by
  sorry

end Dulac.Palomar
