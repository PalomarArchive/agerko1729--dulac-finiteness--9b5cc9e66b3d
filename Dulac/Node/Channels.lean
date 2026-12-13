module

public import Dulac.Summability.Multipliers
public import Dulac.Saddle.RadialPrimitive

@[expose] public section

/-!
# The coefficient equations for a prepared saddle-node

Write the scaled equation as
`x^(k+1) y' = (a + E(x))y + x^(k+1) B(x,y)`.
Expanding the fibre normalizer in powers of y gives one channel
per nonnegative integer. Channel one is resonant. The loss from
the derivative in y is compensated by the nonresonant eigenvalues.
-/

noncomputable section

open Filter Topology

namespace Dulac.Node

open Summability

def shift (n : ℕ) : ℝ := (n : ℝ) - 1

theorem shift_bounds {n : ℕ} (h : n ≠ 1) : 1 ≤ |shift n| ∧ (n : ℝ) + 1 ≤ 3 * |shift n| := by
  rcases Nat.eq_zero_or_pos n with rfl | hp
  · norm_num [shift]
  have hn : 2 ≤ n := by omega
  have h' : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
  unfold shift
  rw [abs_of_nonneg (by linarith)]
  constructor <;> linarith

def channel (n j : ℕ) := n - j + 1

theorem channel_le (n j : ℕ) : (channel n j : ℝ) ≤ n + 1 := by
  unfold channel
  push_cast
  exact add_le_add_left (Nat.cast_le.mpr (Nat.sub_le _ _)) _

def feed (b q : ℕ → ℂ) (n : ℕ) :=
  ∑ j ∈ Finset.range (n + 1), b j * ((channel n j : ℂ) * q (channel n j))

def force (k : ℕ) (E : ℂ) (b q : ℕ → ℂ) (n : ℕ) (x : ℂ) :=
  -(shift n : ℂ) * E * q n - x ^ (k + 1) * feed b q n

structure Data where
  A : Domain
  a : ℝ
  ne : a ≠ 0
  r : ℝ
  grows : 1 < r
  rate : r < Real.exp (A.damping |a|)
  R : ℝ
  Rpos : 0 < R
  size : 2 ≤ A.L * R ^ A.k
  E : Piece (A.dom 0)
  zero : E.f 0 = 0
  b : ℕ → Piece (A.dom 0)
  M : ℝ
  majorant : ∀ n, (∑ j ∈ Finset.range n, (b j).bound) ≤ M
  small : A.price r |a| / |a| * (E.bound + 3 * R ^ (A.k + 1) * M) ≤ 1 / 2
  resonant : 2 * R * M ≤ 1 / 2

namespace Data

variable (D : Data)

def eigen (n : ℕ) := D.a * shift n

abbrev Fam := Family D.A D.r

def weights (x : ℂ) := fun j => (D.b j).f x

def rhs (q : ℕ → ℂ) (n : ℕ) (x : ℂ) := force D.A.k (D.E.f x) (D.weights x) q n x

theorem majorant_nonneg : 0 ≤ D.M := by simpa using D.majorant 0

theorem eigen_le {n : ℕ} (h : n ≠ 1) : |D.a| ≤ |D.eigen n| := by
  rw [eigen, abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) (shift_bounds h).1

def high : Piece (D.A.dom 0) where
  f x := x ^ (D.A.k + 1)
  diff := by fun_prop
  bound := D.R ^ (D.A.k + 1)
  norm_le x hx := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (D.A.radius_le hx D.Rpos.le D.size) _

def upper (n : ℕ) := |shift n| * D.E.bound + D.high.bound * ((n : ℝ) + 1) * D.M

theorem price_bound {n : ℕ} (hn : n ≠ 1) :
    D.A.price D.r |D.a| / |D.eigen n| * D.upper n ≤ 1 / 2 := by
  have hp := D.A.price_pos D.grows D.rate
  have he : 0 < |shift n| := zero_lt_one.trans_le (shift_bounds hn).1
  have h : D.upper n ≤ |shift n| * (D.E.bound + 3 * D.R ^ (D.A.k + 1) * D.M) := by
    have h' := mul_le_mul_of_nonneg_left (shift_bounds hn).2 D.high.nonneg
    have hm := mul_le_mul_of_nonneg_right h' D.majorant_nonneg
    unfold upper
    change _ ≤ |shift n| * (D.E.bound + 3 * D.high.bound * D.M)
    linarith
  refine (mul_le_mul_of_nonneg_left h (div_nonneg hp.le (abs_nonneg _))).trans ?_
  rw [eigen, abs_mul, ← mul_assoc, ← div_div, div_mul_cancel₀ _ he.ne']
  exact D.small

theorem majorize (n : ℕ) {N : ℝ} (hN : 0 ≤ N) :
    (∑ j ∈ Finset.range (n + 1), (D.b j).bound * ((channel n j : ℝ) * N)) ≤
      ((n : ℝ) + 1) * D.M * N := by
  calc
    _ ≤ ∑ j ∈ Finset.range (n + 1), (D.b j).bound * (((n : ℝ) + 1) * N) := by
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (channel_le n j) hN) (D.b j).nonneg
    _ ≤ D.M * (((n : ℝ) + 1) * N) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (D.majorant _) (by positivity)
    _ = _ := by ring

end Data
end Dulac.Node
