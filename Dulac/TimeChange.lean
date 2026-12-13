module

public import Dulac.TimeChange.Orbit
public import Dulac.Uniqueness
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

@[expose] public section

/-!
# Affine saturation (Lemma 7.1)

The original periodic orbit avoids the zero locus of the common factor by ODE
uniqueness. Its complement is the open set where the local time change works
in both directions. This gives an inclusion between the sets of limit cycles.
-/

namespace Dulac

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X Y : E → E} {s : Set E} {f : E → ℝ}

/-- For a continuously differentiable field, every limit cycle survives removal
of *any* continuous scalar factor, even one that vanishes elsewhere. -/
theorem IsLimitCycle.of_smul (hs : IsLimitCycle X s) (hX : ContDiff ℝ 1 X)
    (hf : Continuous f) (hXY : ∀ x, X x = f x • Y x) : IsLimitCycle Y s := by
  have hn : s ⊆ {x | f x ≠ 0} := by
    intro x hx hz
    exact hs.1.ne_zero hX hx (by rw [hXY, hz, zero_smul])
  exact hs.of_smul_on (isOpen_ne_fun hf continuous_const) hn hf.continuousOn
    (fun _ hx => hx) (fun x _ => hXY x)

theorem field_mul (g P Q : Poly) (z : Plane) :
    field (g * P) (g * Q) z = eval g z • field P Q z := by
  simp only [field, eval, map_mul]
  rfl

/-- Lemma 7.1 for an arbitrary common factor. -/
theorem limitCycles_mul_subset (g P Q : Poly) :
    limitCycles (field (g * P) (g * Q)) ⊆ limitCycles (field P Q) :=
  fun _ hs => IsLimitCycle.of_smul hs (contDiff_field _ _) (contDiff_eval g).continuous
    (field_mul g P Q)

/-- Factorization with relatively prime quotients. For the zero field one may
choose the two quotients to be one. -/
theorem exists_saturation (P Q : Poly) :
    ∃ g p q : Poly, P = g * p ∧ Q = g * q ∧ IsRelPrime p q := by
  let := UniqueFactorizationMonoid.toGCDMonoid Poly
  obtain ⟨p, q, hp, hq, hr⟩ := extract_gcd P Q
  exact ⟨gcd P Q, p, q, hp, hq, gcd_isUnit_iff_isRelPrime.mp hr⟩

/-- Reduction of Theorem 1.1 to relatively prime coefficients. -/
theorem dulacFiniteness_of_relPrime
    (h : ∀ P Q : Poly, IsRelPrime P Q → (limitCycles (field P Q)).Finite) :
    DulacFiniteness := by
  intro P Q
  obtain ⟨g, p, q, rfl, rfl, hpq⟩ := exists_saturation P Q
  exact (h p q hpq).subset (limitCycles_mul_subset g p q)

end Dulac
