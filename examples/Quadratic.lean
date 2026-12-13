module

public import Dulac.Trajectory
public import FourCycles.Conclusion

@[expose] public section

/-!
# Compatibility with the H(2) proof

Optional example for use with the companion FourCycles library. Nothing
in the general Dulac development imports the quadratic-field bound.
-/

namespace Dulac

theorem periodic_iff_fourCycles (F : FourCycles.Field) (s : Set Plane) :
    IsPeriodicOrbit F.eval s ↔ F.PeriodicOrbit s := by
  constructor
  · rintro ⟨γ, h, p, n, he⟩
    exact ⟨γ, h, n, p, he⟩
  · rintro ⟨γ, h, n, p, he⟩
    exact ⟨γ, h, p, n, he⟩

/-- This also compares the two open-neighbourhood conventions. -/
theorem limitCycles_eq_quadraticODE (F : FourCycles.Field) :
    limitCycles F.eval = QuadraticODE.cycles F.eval := by
  rw [QuadraticODE.cycles_eq]
  simp only [limitCycles, IsLimitCycle, FourCycles.Field.cycles, periodic_iff_fourCycles]

theorem quadratic_bound (P Q : Poly) (hP : P.totalDegree ≤ 2) (hQ : Q.totalDegree ≤ 2) :
    (limitCycles (field P Q)).encard ≤ 4 := by
  have h : QuadraticODE.quadratic (field P Q) := ⟨P, Q, hP, hQ, fun _ => rfl⟩
  obtain ⟨F, he⟩ := (FourCycles.Field.representable_iff _).mpr h
  have h4 := (QuadraticODE.bound.1 _ h).2.1
  rw [← he] at h4 ⊢
  rwa [limitCycles_eq_quadraticODE]

theorem quadratic_finiteness (P Q : Poly) (hP : P.totalDegree ≤ 2) (hQ : Q.totalDegree ≤ 2) :
    (limitCycles (field P Q)).Finite :=
  Set.finite_of_encard_le_coe (k := 4) (quadratic_bound P Q hP hQ)

end Dulac

#print axioms Dulac.quadratic_finiteness
