module

public import Dulac.Resolution.Order
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

@[expose] public section

/-! # Degree and order on the exceptional line -/

namespace Dulac.Resolution

open Dulac.Geometry (v2 eq_of_off_zero)
open Polynomial

noncomputable section

abbrev Uni := Polynomial ℂ

theorem eval_reverse (A : Uni) {t : ℂ} (ht : t ≠ 0) :
    A.reverse.eval t = t^A.natDegree * A.eval t⁻¹ := by
  let _ := invertibleOfNonzero (inv_ne_zero ht)
  have h := eval₂_reverse_mul_pow (RingHom.id ℂ) t⁻¹ A
  simp only [invOf_eq_inv, inv_inv, eval₂_id, inv_pow] at h
  rw [← h, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero _ ht), mul_one]

theorem reciprocal_degree (A B : Uni) (n : ℕ)
    (h : ∀ t ≠ 0, B.eval t = t^n * A.eval t⁻¹) :
    A.natDegree ≤ n ∧ (A ≠ 0 → A.natDegree = n → B.eval 0 ≠ 0) := by
  by_cases ha : A = 0
  · simp [ha]
  rcases lt_or_ge A.natDegree n with hd | hd
  · exact ⟨hd.le, fun _ he => (hd.ne he).elim⟩
  have h0 : A.reverse.eval 0 = (0 : ℂ)^(A.natDegree-n) * B.eval 0 := by
    refine eq_of_off_zero (f := fun t => A.reverse.eval t)
      (g := fun t => t^(A.natDegree-n) * B.eval t)
      A.reverse.continuous ((continuous_id.pow _).mul B.continuous) ?_ 0
    intro t ht
    rw [eval_reverse A ht, h t ht, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hd]
  have hn : A.reverse.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse]
    exact leadingCoeff_ne_zero.mpr ha
  rw [h0] at hn
  have hm : A.natDegree - n = 0 := by
    by_contra hh
    exact hn (by rw [zero_pow hh, zero_mul])
  exact ⟨by omega, fun _ _ hB => hn (by rw [hB, mul_zero])⟩

variable {p q : Poly} {n m k : ℕ}

theorem Parts.degree (P : Parts p n) :
    (restriction P.u).natDegree ≤ n ∧
      (restriction P.u ≠ 0 → (restriction P.u).natDegree = n → v2 P.v 0 0 ≠ 0) := by
  rw [← eval_restriction]
  refine reciprocal_degree _ _ _ ?_
  intro t ht
  simpa [Parts.swap] using P.swap.change_chart 0 t ht

theorem Parts.vertical_axis (P : Parts p n) :
    restriction p = X^n * restriction (flip P.v) := by
  apply Polynomial.funext
  intro t
  simpa using P.vertical t 0

/-- A nonzero coefficient at or below the stated order. -/
def Small (A : Uni) (m : ℕ) : Prop := ∃ j ≤ m, A.coeff j ≠ 0

variable {A B : Uni}

theorem Small.mono (h : Small A m) (hm : m ≤ n) : Small A n :=
  let ⟨i, hi, hc⟩ := h
  ⟨i, hi.trans hm, hc⟩

theorem Small.of_degree (ha : A ≠ 0) (hd : A.natDegree ≤ n) : Small A n :=
  ⟨A.natDegree, hd, leadingCoeff_ne_zero.mpr ha⟩

theorem Small.deduct (h : Small (X^k * A) m) : k ≤ m ∧ Small A (m-k) := by
  obtain ⟨j, hj, hn⟩ := h
  rw [coeff_X_pow_mul'] at hn
  split_ifs at hn with h
  · exact ⟨by omega, j-k, by omega, hn⟩
  · exact (hn rfl).elim

theorem Small.of_add (h : Small (A+B) m) : Small A m ∨ Small B m := by
  obtain ⟨j, hj, hn⟩ := h
  by_cases ha : A.coeff j = 0
  · right
    exact ⟨j, hj, by simpa [ha] using hn⟩
  · exact .inl ⟨j,hj,ha⟩

theorem small_zero : Small A 0 ↔ A.eval 0 ≠ 0 := by
  simp [Small, coeff_zero_eq_eval_zero]

theorem Small.ne_zero (h : Small A m) : A ≠ 0 := by
  rintro rfl
  simp [Small] at h

theorem Parts.order_le (P : Parts p n) (h : Small (restriction p) m) : n ≤ m := by
  rw [P.vertical_axis] at h
  exact h.deduct.1

theorem Parts.vertical_ne (P : Parts p n) (h : Small (restriction p) n) :
    v2 P.v 0 0 ≠ 0 := by
  rw [P.vertical_axis] at h
  have h' := h.deduct.2
  simpa [small_zero] using h'

def shift (p : Poly) (a : ℝ) := subst p (MvPolynomial.X 0) (MvPolynomial.X 1 + MvPolynomial.C a)

@[simp] theorem v2_shift (p : Poly) (a : ℝ) (x y : ℂ) : v2 (shift p a) x y = v2 p x (y+a) := by
  simp [shift]

@[simp] theorem shift_zero (p : Poly) : shift p 0 = p := v2_ext (by simp)

theorem restriction_shift (p : Poly) (a : ℝ) :
    restriction (shift p a) = (restriction p).comp (X + C (a : ℂ)) :=
  Polynomial.funext (by simp)

theorem restriction_shift_ne (a : ℝ) (h : restriction p ≠ 0) : restriction (shift p a) ≠ 0 := by
  intro he
  apply h
  apply Polynomial.funext
  intro y
  have he' := congrArg (Polynomial.eval (y - (a : ℂ))) he
  simpa using he'

theorem shift_small (a : ℝ) (h : restriction p ≠ 0) (hd : (restriction p).natDegree ≤ n) :
    Small (restriction (shift p a)) n := by
  apply Small.of_degree (restriction_shift_ne a h)
  rw [restriction_shift]
  exact natDegree_comp_le.trans (by simpa using hd)

end
end Dulac.Resolution
