module

public import Dulac.Saddle.FinitePreparation

@[expose] public section

/-!
# Channels for the scalar first integral

A monomial splits into a pure power of the resonant monomial and
a reduced bidegree. On reduced bidegrees the nonzero eigenvalues
of the Euler operator control both exponents uniformly.
-/

noncomputable section

open Set Filter Topology

namespace Dulac.Saddle.Resonance
open Dulac.Saddle.Finite

def Channel (ρ : Rational) := {i : ℕ × ℕ // i.1 < ρ.p ∨ i.2 < ρ.q}

namespace Channel

variable {ρ : Rational}

abbrev x (i : Channel ρ) := i.val.1
abbrev y (i : Channel ρ) := i.val.2

instance : Zero (Channel ρ) := ⟨⟨(0,0),Or.inl ρ.pp⟩⟩

def carry (ρ : Rational) (m n : ℕ) := min (m / ρ.p) (n / ρ.q)

lemma carry_x (ρ : Rational) (m n : ℕ) : ρ.p * carry ρ m n ≤ m :=
  (Nat.mul_le_mul_left _ (min_le_left _ _)).trans (Nat.mul_div_le _ _)

lemma carry_y (ρ : Rational) (m n : ℕ) : ρ.q * carry ρ m n ≤ n :=
  (Nat.mul_le_mul_left _ (min_le_right _ _)).trans (Nat.mul_div_le _ _)

def reduce (ρ : Rational) (m n : ℕ) : Channel ρ := by
  refine ⟨(m-ρ.p*carry ρ m n,n-ρ.q*carry ρ m n),?_⟩
  unfold carry
  rcases le_total (m/ρ.p) (n/ρ.q) with h | h
  · left
    rw [min_eq_left h,←Nat.mod_eq_sub_mul_div]
    exact Nat.mod_lt _ ρ.pp
  · right
    rw [min_eq_right h,←Nat.mod_eq_sub_mul_div]
    exact Nat.mod_lt _ ρ.qp

lemma reduce_x (ρ : Rational) (m n : ℕ) : (reduce ρ m n).x + ρ.p*carry ρ m n = m :=
  Nat.sub_add_cancel (carry_x ρ m n)

lemma reduce_y (ρ : Rational) (m n : ℕ) : (reduce ρ m n).y + ρ.q*carry ρ m n = n :=
  Nat.sub_add_cancel (carry_y ρ m n)

def base (ρ : Rational) (z : Axis.Point) := term ρ.p ρ.q z

def mon (i : Channel ρ) (z : Axis.Point) := term i.x i.y z

lemma mon_zero (z : Axis.Point) : mon (0:Channel ρ) z = 1 := by
  change z.1^0*z.2^0=1
  simp

lemma split (ρ : Rational) (m n : ℕ) (z : Axis.Point) :
    (reduce ρ m n).mon z * base ρ z ^ carry ρ m n = term m n z := by
  unfold mon base
  rw [←ρ.term_mul]
  unfold term
  rw [mul_mul_mul_comm,←pow_add,←pow_add,reduce_x,reduce_y]

def eigen (i : Channel ρ) := (i.x:ℝ)-i.y*ρ.val

lemma eigen_ne {i : Channel ρ} (hi : i ≠ 0) : i.eigen ≠ 0 := by
  intro h
  obtain ⟨k,hk,hk'⟩ := ρ.resonant (sub_eq_zero.mp h)
  have hk₀ : k = 0 := by
    by_contra hn
    have hpos : 1 ≤ k := Nat.pos_of_ne_zero hn
    rcases i.property with hh | hh
    · have hle := Nat.mul_le_mul_left ρ.p hpos
      rw [mul_one,←hk] at hle
      exact hh.not_ge hle
    · have hle := Nat.mul_le_mul_left ρ.q hpos
      rw [mul_one,←hk'] at hle
      exact hh.not_ge hle
  rw [hk₀,mul_zero] at hk hk'
  exact hi (Subtype.ext (Prod.ext hk hk'))

lemma eigen_gap {i : Channel ρ} (hi : i ≠ 0) : 1 ≤ (ρ.q:ℝ)*|i.eigen| := by
  have hq : 0 < (ρ.q:ℝ) := Nat.cast_pos.mpr ρ.qp
  let z : ℤ := (ρ.q:ℤ)*i.x - (ρ.p:ℤ)*i.y
  have he : (z:ℝ) = ρ.q*i.eigen := by
    unfold z eigen Rational.val
    push_cast
    field_simp
  have hz : z ≠ 0 := by
    intro hz
    rw [hz,Int.cast_zero] at he
    exact mul_ne_zero hq.ne' (eigen_ne hi) he.symm
  have h₁ : 1 ≤ |z| := abs_pos.mpr hz
  have h₂ : 1 ≤ |(z:ℝ)| := by exact_mod_cast h₁
  rwa [he,abs_mul,abs_of_pos hq] at h₂

lemma y_bound (i : Channel ρ) : (i.y:ℝ) ≤ ρ.q + |i.eigen|/ρ.val := by
  have hp := ρ.pos
  have hq : (ρ.q:ℝ)*ρ.val = ρ.p := by
    simpa using (ρ.resonance 1).symm
  rcases i.property with hi | hi
  · have h : (i.x:ℝ) ≤ ρ.p := Nat.cast_le.mpr hi.le
    have he := neg_le_abs i.eigen
    apply (mul_le_mul_iff_left₀ hp).mp
    rw [add_mul,div_mul_cancel₀ _ hp.ne',hq]
    unfold eigen at *
    linarith
  · exact (Nat.cast_le.mpr hi.le).trans (le_add_of_nonneg_right (by positivity))

def rate (i : Channel ρ) (c : ℝ) := i.eigen / (ρ.q*c)

def gap (ρ : Rational) (c : ℝ) := ((ρ.q:ℝ)^2 * |c|)⁻¹

lemma gap_pos (ρ : Rational) {c : ℝ} (hc : c ≠ 0) : 0 < gap ρ c := by
  have := ρ.qp
  unfold gap
  positivity

lemma rate_gap {i : Channel ρ} (hi : i ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    gap ρ c ≤ |i.rate c| := by
  have hq : 0 < (ρ.q:ℝ) := Nat.cast_pos.mpr ρ.qp
  have hb := abs_pos.mpr hc
  rw [gap,rate,abs_div,abs_mul,abs_of_pos hq,←one_div]
  field_simp
  exact eigen_gap hi

def damping (i : Channel ρ) (k : ℕ) := (i.y:ℝ)/ρ.q + (k+1:ℕ)

def loss (ρ : Rational) (k : ℕ) (c : ℝ) := (k+2:ℕ) / gap ρ c + |c|/ρ.val

lemma damping_nonneg (i : Channel ρ) (k : ℕ) : 0 ≤ i.damping k := by
  unfold damping; positivity

lemma loss_pos (ρ : Rational) (k : ℕ) {c : ℝ} (hc : c ≠ 0) : 0 < loss ρ k c := by
  have := gap_pos ρ hc
  have := ρ.pos
  unfold loss
  positivity

lemma damping_le {i : Channel ρ} (hi : i ≠ 0) {c : ℝ} (hc : c ≠ 0) (k : ℕ) :
    i.damping k ≤ loss ρ k c * |i.rate c| := by
  have hq : 0 < (ρ.q:ℝ) := Nat.cast_pos.mpr ρ.qp
  have hp := ρ.pos
  have hb := abs_pos.mpr hc
  have hg := gap_pos ρ hc
  have hi' : ((k+2:ℕ):ℝ) ≤ (k+2:ℕ)/gap ρ c * |i.rate c| := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hg]
    exact mul_le_mul_of_nonneg_left (rate_gap hi hc) (by positivity)
  have he : |i.eigen| / ρ.val / ρ.q = |c| / ρ.val * |i.rate c| := by
    rw [rate,abs_div,abs_mul,abs_of_pos hq]
    field_simp
  have hy := div_le_div_of_nonneg_right i.y_bound hq.le
  rw [add_div,div_self hq.ne',he] at hy
  unfold damping loss
  rw [add_mul]
  push_cast at *
  linarith only [hi',hy]

end Channel
end Dulac.Saddle.Resonance
