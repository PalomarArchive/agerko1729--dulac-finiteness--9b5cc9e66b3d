module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-!
# The statement of Dulac finiteness (Theorem 1.1)

An orbit is a subset of the plane. Isolation means there is an open
neighbourhood containing no other whole nonconstant periodic trajectory.
-/

namespace Dulac

abbrev Plane := ℝ × ℝ

abbrev Poly := MvPolynomial (Fin 2) ℝ

noncomputable def eval (P : Poly) (z : Plane) : ℝ :=
  MvPolynomial.eval ![z.1, z.2] P

noncomputable def field (P Q : Poly) (z : Plane) : Plane :=
  (eval P z, eval Q z)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The image of an entire nonconstant ODE solution with positive period. -/
def IsPeriodicOrbit (X : E → E) (s : Set E) : Prop :=
  ∃ γ : ℝ → E, (∀ t, HasDerivAt γ (X (γ t)) t) ∧
    (∃ T : ℝ, 0 < T ∧ Function.Periodic γ T) ∧
    (∃ a b, γ a ≠ γ b) ∧ Set.range γ = s

/-- A periodic orbit isolated among periodic orbits of the same field. -/
def IsLimitCycle (X : E → E) (s : Set E) : Prop :=
  IsPeriodicOrbit X s ∧ ∃ U : Set E, IsOpen U ∧ s ⊆ U ∧
    ∀ s', IsPeriodicOrbit X s' → s' ⊆ U → s' = s

/-- Counting images identifies different parametrizations of one trajectory. -/
def limitCycles (X : E → E) : Set (Set E) := {s | IsLimitCycle X s}

/-- The proposition to be proved. There is no restriction on degrees or coefficients. -/
def DulacFiniteness : Prop := ∀ P Q : Poly, (limitCycles (field P Q)).Finite

end Dulac
