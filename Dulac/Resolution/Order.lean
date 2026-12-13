module

public import Dulac.Resolution.Blowup
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

/-!
# Order at the blow-up centre

We test vanishing to a given order by dividing the pullback on the
two standard charts. The leading forms on the exceptional projective
line determine each other.
-/

namespace Dulac.Resolution

open MvPolynomial Set
open Dulac.Geometry (v2 eq_of_off_zero)
noncomputable section

def flip (p : Poly) : Poly := subst p (X 1) (X 0)

@[simp] theorem v2_flip (p : Poly) (x y : ℂ) : v2 (flip p) x y = v2 p y x := by
  simp [flip]

@[simp] theorem flip_flip (p : Poly) : flip (flip p) = p := v2_ext (by simp)

theorem finite_flip {p q : Poly} (h : (zeros p q).Finite) : (zeros (flip q) (flip p)).Finite := by
  refine (h.image Prod.swap).subset ?_
  rintro ⟨x,y⟩ hz
  exact ⟨(y,x), by simpa [zeros, and_comm] using hz, rfl⟩

theorem continuous_v2 {A : Type*} [TopologicalSpace A] {f g : A → ℂ} (p : Poly)
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun t => v2 p (f t) (g t)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [v2_C]; exact continuous_const
  | add p q hp hq => simp only [v2_add]; exact hp.add hq
  | mul_X p i hp =>
    fin_cases i
    · simp; exact hp.mul hf
    · simp; exact hp.mul hg

def line (p : Poly) : Poly := subst p 0 (X 1)

@[simp] theorem v2_line (p : Poly) (x y : ℂ) : v2 (line p) x y = v2 p 0 y := by simp [line]

theorem divide_difference (p : Poly) : ∃ q, p = line p + X 0 * q := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, v2_ext (by simp)⟩
  | add p q hp hq =>
    obtain ⟨u, hu⟩ := hp
    obtain ⟨v, hv⟩ := hq
    refine ⟨u+v, ?_⟩
    rw [show line (p+q) = line p + line q by apply v2_ext; simp]
    linear_combination hu + hv
  | mul_X p i hp =>
    obtain ⟨u, hu⟩ := hp
    fin_cases i
    · exact ⟨p, v2_ext (by simp [mul_comm])⟩
    · refine ⟨u * X 1, ?_⟩
      change p * X 1 = line (p * X 1) + X 0 * (u * X 1)
      rw [show line (p * X 1) = line p * X 1 by apply v2_ext; simp]
      linear_combination X 1 * hu

theorem divide_axis {p : Poly} (h : ∀ y, v2 p 0 y = 0) : ∃ q, p = X 0 * q := by
  obtain ⟨q, he⟩ := divide_difference p
  have hh : line p = 0 := Geometry.v2_ext_zero (by simp [h])
  exact ⟨q, by simpa [hh] using he⟩

structure Parts (p : Poly) (n : ℕ) where
  u : Poly
  v : Poly
  hor : pull 0 p = X 0 ^ n * u
  ver : pull 0 (flip p) = X 0 ^ n * v

variable {p q : Poly} {n : ℕ}

def Parts.swap (h : Parts p n) : Parts (flip p) n :=
  ⟨h.v, h.u, h.ver, by simpa using h.hor⟩

def Parts.initial (p : Poly) : Parts p 0 :=
  ⟨pull 0 p, pull 0 (flip p), by simp, by simp⟩

theorem Parts.horizontal (h : Parts p n) (x y : ℂ) :
    v2 p x (x*y) = x^n * v2 h.u x y := by
  simpa using congrArg (fun f => v2 f x y) h.hor

theorem Parts.vertical (h : Parts p n) (x y : ℂ) :
    v2 p (x*y) x = x^n * v2 h.v x y := by
  simpa using congrArg (fun f => v2 f x y) h.ver

theorem Parts.change_chart (h : Parts p n) (x y : ℂ) (hy : y ≠ 0) :
    v2 h.u x y = y^n * v2 h.v (x*y) y⁻¹ := by
  refine eq_of_off_zero (f := fun t => v2 h.u t y) (g := fun t => y^n * v2 h.v (t*y) y⁻¹)
    (continuous_v2 h.u continuous_id continuous_const)
    (continuous_const.mul (continuous_v2 h.v (continuous_id.mul continuous_const) continuous_const))
    ?_ x
  intro t ht
  apply mul_left_cancel₀ (pow_ne_zero n ht)
  rw [← h.horizontal, ← mul_assoc, ← mul_pow, ← h.vertical, mul_inv_cancel_right₀ hy]

theorem Parts.flip_zero (h : Parts p n) (hu : ∀ y, v2 h.u 0 y = 0) (y : ℂ) :
    v2 h.v 0 y = 0 := by
  refine eq_of_off_zero (f := v2 h.v 0) (g := fun _ => 0)
    (continuous_v2 h.v continuous_const continuous_id) continuous_const ?_ y
  intro t ht
  simpa [Parts.swap, hu] using h.swap.change_chart 0 t ht

theorem Parts.increase (h : Parts p n) (hu : ∀ y, v2 h.u 0 y = 0) : Nonempty (Parts p (n+1)) := by
  obtain ⟨u, he⟩ := divide_axis hu
  obtain ⟨v, he'⟩ := divide_axis (h.flip_zero hu)
  exact ⟨⟨u,v, by rw [h.hor, he, pow_succ, mul_assoc], by rw [h.ver, he', pow_succ, mul_assoc]⟩⟩

theorem Parts.one (h : v2 p 0 0 = 0) : Nonempty (Parts p 1) :=
  (Parts.initial p).increase (by simp [Parts.initial, h])

/-- An elimination identity bounds the common order of the two coefficients. -/
theorem Bound.parts {k : ℕ} (hb : Bound p q k) (P : Parts p n) (Q : Parts q n) : n ≤ k := by
  by_contra! h
  obtain ⟨a,b,M,hM,he⟩ := hb
  apply_fun pull 0 at he
  simp only [map_add, map_mul, map_pow, pull_X, P.hor, Q.hor] at he
  have he' : X 0 ^ (n-k) * (pull 0 a * P.u + pull 0 b * Q.u) = pull 0 M := by
    apply mul_left_cancel₀ (pow_ne_zero k (X_ne_zero (R := ℝ) (0 : Fin 2)))
    have hd : (X 0 : Poly)^n = X 0^k * X 0^(n-k) := by rw [← pow_add]; congr 1; omega
    rw [hd] at he
    linear_combination he
  have hv := congrArg (fun f => v2 f 0 0) he'
  simp [show n-k ≠ 0 by omega] at hv
  exact hM hv.symm

structure Initial (p q : Poly) where
  n : ℕ
  pos : 0 < n
  P : Parts p n
  Q : Parts q n
  active : ∃ y, v2 P.u 0 y ≠ 0 ∨ v2 Q.u 0 y ≠ 0

theorem exists_initial (hf : (zeros p q).Finite) (h : (0,0) ∈ zeros p q) :
    Nonempty (Initial p q) := by
  obtain ⟨k, hk⟩ := exists_bound hf
  obtain ⟨P⟩ := Parts.one h.1
  obtain ⟨Q⟩ := Parts.one h.2
  suffices ∀ j i, 0 < i → k < i + j → Parts p i → Parts q i → Nonempty (Initial p q) from
    this k 1 (by omega) (by omega) P Q
  intro j
  induction j with
  | zero =>
    intro i hi hj P Q
    have := hk.parts P Q
    omega
  | succ j ih =>
    intro i hi hj P Q
    by_cases he : ∃ y, v2 P.u 0 y ≠ 0 ∨ v2 Q.u 0 y ≠ 0
    · exact ⟨⟨i, hi, P, Q, he⟩⟩
    push Not at he
    obtain ⟨P'⟩ := P.increase (fun y => (he y).1)
    obtain ⟨Q'⟩ := Q.increase (fun y => (he y).2)
    exact ih (i+1) (by omega) (by omega) P' Q'

end
end Dulac.Resolution
