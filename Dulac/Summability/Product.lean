module

public import Dulac.Summability.Sum
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

@[expose] public section

/-!
# Arithmetic on directional families

Grades add in the Cauchy product. In particular no restriction
or change of rate is needed for multiplication.
-/

noncomputable section

namespace Dulac.Summability.Family

variable {A : Domain} {r : ℝ} (p q : Family A r)

def const (hr : 1 < r) (z : ℂ) : Family A r :=
  single hr 0 ⟨fun _ => z, differentiableOn_const _, ‖z‖, fun _ _ => le_rfl⟩

@[simp] theorem cost_const (hr : 1 < r) (z : ℂ) : (const (A := A) hr z).cost = ‖z‖ := by simp [const]
@[simp] theorem value_const (hr : 1 < r) (z x : ℂ) : (const (A := A) hr z).value x = z := by simp [const]

def scale (z : ℂ) : Family A r where
  grows := p.grows
  term l :=
    { f x := z * (p.term l).f x
      diff := (p.term l).diff.const_mul _
      bound := ‖z‖ * (p.term l).bound
      norm_le := by
        intro x hx
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((p.term l).norm_le _ hx) (norm_nonneg _) }
  summable := by
    simpa only [mul_left_comm (r ^ _)] using p.summable.mul_left ‖z‖

theorem value_scale (z x : ℂ) : (p.scale z).value x = z * p.value x := tsum_mul_left

theorem cost_scale (z : ℂ) : (p.scale z).cost = ‖z‖ * p.cost := by
  simp only [cost, scale, mul_left_comm (r ^ _), tsum_mul_left]

def plus : Family A r where
  grows := p.grows
  term l :=
    { f := (p.term l).f + (q.term l).f
      diff := (p.term l).diff.add (q.term l).diff
      bound := (p.term l).bound + (q.term l).bound
      norm_le _ hx := (norm_add_le _ _).trans (add_le_add ((p.term l).norm_le _ hx) ((q.term l).norm_le _ hx)) }
  summable := by simpa only [mul_add] using p.summable.add q.summable

theorem value_plus {x : ℂ} (hx : x ∈ A.common) : (p.plus q).value x = p.value x + q.value x :=
  (p.summable_norm hx).of_norm.tsum_add (q.summable_norm hx).of_norm

theorem cost_plus : (p.plus q).cost = p.cost + q.cost := by
  simp only [cost, plus, mul_add, p.summable.tsum_add q.summable]

def envelope (l : ℕ) := ∑ i ∈ Finset.range (l + 1), (p.term i).bound * (q.term (l - i)).bound

theorem envelope_sum : HasSum (fun l => r ^ l * envelope p q l) (p.cost * q.cost) := by
  have he := hasSum_sum_range_mul_of_summable_norm p.summable.norm q.summable.norm
  refine he.congr_fun fun l => ?_
  unfold envelope
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hpow : r ^ l = r ^ i * r ^ (l - i) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  rw [hpow]
  ring

def productTerm (l : ℕ) : Piece (A.dom l) where
  f x := ∑ i ∈ Finset.range (l + 1), (p.term i).f x * (q.term (l - i)).f x
  diff := by
    refine DifferentiableOn.fun_sum fun i hi => ?_
    exact ((p.term i).diff.mono (A.antitone (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))).mul
      ((q.term (l - i)).diff.mono (A.antitone (Nat.sub_le _ _)))
  bound := envelope p q l
  norm_le x hx := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    exact (norm_mul_le _ _).trans (mul_le_mul
      ((p.term i).norm_le x (A.antitone (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hx))
      ((q.term (l - i)).norm_le x (A.antitone (Nat.sub_le _ _) hx))
      (norm_nonneg _) (p.bound_nonneg _))

def product : Family A r where
  grows := p.grows
  term := productTerm p q
  summable := (envelope_sum p q).summable

theorem cost_product : (p.product q).cost = p.cost * q.cost := (envelope_sum p q).tsum_eq

theorem value_product {x : ℂ} (hx : x ∈ A.common) : (p.product q).value x = p.value x * q.value x :=
  (hasSum_sum_range_mul_of_summable_norm (p.summable_norm hx) (q.summable_norm hx)).tsum_eq

end Dulac.Summability.Family
