module

public import Dulac.Geometry.Form
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# An elimination bound for a polynomial singularity

If the complex zeros of the pair are finite, some power of the first
coordinate belongs to the ideal of the pair locally at zero. We retain
the local unit as a polynomial in an exact identity.
-/

namespace Dulac.Resolution

open MvPolynomial Set
open Dulac.Geometry (v2 v2_neg)

noncomputable section

def zeros (p q : Poly) := {z : ℂ × ℂ | v2 p z.1 z.2 = 0 ∧ v2 q z.1 z.2 = 0}

@[simp] theorem v2_mul (p q : Poly) (x y : ℂ) : v2 (p*q) x y = v2 p x y * v2 q x y :=
  eval₂_mul _ _

@[simp] theorem v2_add (p q : Poly) (x y : ℂ) : v2 (p+q) x y = v2 p x y + v2 q x y :=
  eval₂_add _ _

@[simp] theorem v2_sub (p q : Poly) (x y : ℂ) : v2 (p-q) x y = v2 p x y - v2 q x y :=
  eval₂_sub _ _ _

@[simp] theorem v2_pow (p : Poly) (n : ℕ) (x y : ℂ) : v2 (p^n) x y = v2 p x y ^ n :=
  eval₂_pow _ _

@[simp] theorem v2_X (x y : ℂ) : v2 (X 0) x y = x := by simp [v2]
@[simp] theorem v2_Y (x y : ℂ) : v2 (X 1) x y = y := by simp [v2]
@[simp] theorem v2_C (r : ℝ) (x y : ℂ) : v2 (C r) x y = r := by simp [v2]
@[simp] theorem v2_one (x y : ℂ) : v2 1 x y = 1 := by simp [v2]
@[simp] theorem v2_zero (x y : ℂ) : v2 0 x y = 0 := by simp [v2]

theorem v2_ext {p q : Poly} (h : ∀ x y, v2 p x y = v2 q x y) : p = q := by
  apply sub_eq_zero.mp
  apply Geometry.v2_ext_zero
  simp [h]

def subst (p a b : Poly) : Poly := eval₂ C ![a, b] p

@[simp] theorem v2_subst (p a b : Poly) (x y : ℂ) :
    v2 (subst p a b) x y = v2 p (v2 a x y) (v2 b x y) := by
  unfold v2 subst
  rw [← eval₂_assoc]
  congr 1
  funext i
  fin_cases i <;> rfl

def factor (z : ℂ) : Poly := (X 0 - C z.re)^2 + C z.im ^ 2

theorem v2_factor (z x y : ℂ) : v2 (factor z) x y = (x-z)*(x-starRingEnd ℂ z) := by
  simp only [factor, v2_pow, v2_sub, v2_add, v2_C, v2_X]
  apply Complex.ext <;> simp [pow_two] <;> ring

theorem vanish_finite {Z : Set ℂ} (hZ : Z.Finite) :
    ∃ M : Poly, v2 M 0 0 ≠ 0 ∧ ∀ x ∈ Z, ∀ y, x * v2 M x y = 0 := by
  induction Z, hZ using Set.Finite.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | @insert z Z hn _ ih =>
    obtain ⟨M, hM, h⟩ := ih
    by_cases hz : z = 0
    · refine ⟨M, hM, ?_⟩
      rintro x (rfl | hx) y
      · simp [hz]
      · exact h x hx y
    · refine ⟨M * factor z, by simp [v2_factor, hM, hz], ?_⟩
      rintro x (rfl | hx) y
      · simp [v2_factor]
      · rw [v2_mul, ← mul_assoc, h x hx, zero_mul]

/-- Local membership of xⁿ in the ideal of two real polynomials. -/
def Bound (p q : Poly) (n : ℕ) : Prop :=
  ∃ a b M : Poly, v2 M 0 0 ≠ 0 ∧ a*p + b*q = X 0 ^ n * M

theorem exists_bound {p q : Poly} (h : (zeros p q).Finite) : ∃ n, Bound p q n := by
  obtain ⟨M, hM, hZ⟩ := vanish_finite (h.image Prod.fst)
  let I := Ideal.span ({p, q} : Set Poly)
  have hr : X 0 * M ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro z hz
    have hv : ![z 0, z 1] = z := by funext i; fin_cases i <;> rfl
    have he (s : Poly) : v2 s (z 0) (z 1) = aeval z s := by
      unfold v2
      rw [hv]
      rfl
    have hm : (z 0, z 1) ∈ zeros p q := by
      change v2 p (z 0) (z 1) = 0 ∧ v2 q (z 0) (z 1) = 0
      rw [he, he]
      exact ⟨hz _ (Ideal.subset_span (by simp)), hz _ (Ideal.subset_span (by simp))⟩
    rw [← he, v2_mul, v2_X]
    exact hZ _ ⟨_, hm, rfl⟩ _
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hr
  rw [mul_pow] at hn
  obtain ⟨a,b,he⟩ := Ideal.mem_span_pair.mp hn
  exact ⟨n, a, b, M^n, by simp [hM], he⟩

theorem Bound.pos {p q : Poly} {n : ℕ} (h : Bound p q n) (hz : (0,0) ∈ zeros p q) : 0 < n := by
  obtain ⟨a,b,M,hM,he⟩ := h
  by_contra! hn
  have he' := congrArg (fun f => v2 f 0 0) he
  change v2 p 0 0 = 0 ∧ v2 q 0 0 = 0 at hz
  simp [show n = 0 by omega, hz.1, hz.2] at he'
  exact hM he'.symm

end
end Dulac.Resolution
