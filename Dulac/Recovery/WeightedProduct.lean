module

public import Dulac.Recovery.Presentation
public import Dulac.Recovery.Naturality
public import Dulac.Recovery.Product
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

@[expose] public section

/-!
# Multiplication of weighted presentations

We group product terms by the *sum* of the indices. This gives equality
for the product of the two exponential weights and preserves all domain
inclusions. Coefficients commute with multiplication as in Theorem 3.13(iv).
-/

noncomputable section

namespace Dulac.Recovery.Presentation

variable {G : Grid} {w : Weights} {E : Type*}
  [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E]
  (p q : Presentation G w E)

lemma core_subset (w : Weights) {i n : ℕ} (hi : i ≤ n) :
    (w.core n).domain ⊆ (w.core i).domain := w.shrink_subset hi (le_refl w.order)

def toCore (n i : ℕ) : Ser G (w.core n) E :=
  if hi : i ≤ n then Ser.transport (d := w.core i) (e := w.core n)
    (ContinuousLinearMap.id ℂ E) (Set.Subset.refl _)
    (core_subset w hi) (p.restriction i) else 0

private lemma point_toCore {i n : ℕ} (hi : i ≤ n) (T : (w.core n).domain) :
    Ser.point G (w.core n) E T (p.toCore n i) = p.f i T.val := by
  rw [toCore,dite_eq_left hi,Ser.point_transport,ContinuousLinearMap.id_apply,← p.onCore]

private lemma coeff_toCore {i n : ℕ} (hi : i ≤ n) (a : ℝ) :
    Ser.coeff G (w.core n) E a (p.toCore n i) = p.part a i := by
  rw [toCore,dite_eq_left hi,Ser.coeff_transport,ContinuousLinearMap.id_apply]
  rfl

def envelope (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), p.bound i * q.bound (n-i)

omit [CompleteSpace E] in
lemma envelope_sum :
    HasSum (fun n ↦ w.rate^n * envelope p q n) (p.cost*q.cost) := by
  have hm (r : Presentation G w E) : Summable (fun i ↦ ‖w.rate^i * r.bound i‖) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg ((r.bound_nonneg _).trans (r.bound_le _))]
      using r.summable
  have he := hasSum_sum_range_mul_of_summable_norm (hm p) (hm q)
  refine he.congr_fun fun n ↦ ?_
  unfold envelope
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hpow : w.rate^n = w.rate^i * w.rate^(n-i) := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  rw [hpow]
  ring

variable (hG : ∀ a ∈ G.points, ∀ b ∈ G.points, a+b ∈ G.points)

/-- Cauchy product in the summand index. -/
def product : Presentation G w E where
  f n T := ∑ i ∈ Finset.range (n+1), p.f i T * q.f (n-i) T
  bound := envelope p q
  norm_le n T hT := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    exact (norm_mul_le _ _).trans (mul_le_mul
      (p.norm_le _ _ (w.dom_antitone (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hT))
      (q.norm_le _ _ (w.dom_antitone (Nat.sub_le n i) hT)) (norm_nonneg _) (p.bound_nonneg _))
  holo n := by
    refine DifferentiableOn.fun_sum fun i hi ↦ ?_
    exact ((p.holo _).mono (w.dom_antitone (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))).mul
      ((q.holo _).mono (w.dom_antitone (Nat.sub_le n i)))
  restriction n := ∑ i ∈ Finset.range (n+1), Ser.product hG (p.toCore n i) (q.toCore n (n-i))
  onCore n T := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Ser.point_product,p.point_toCore (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),
      q.point_toCore (Nat.sub_le n i)]
  summable := (envelope_sum p q).summable

theorem cost_product : (p.product q hG).cost = p.cost * q.cost :=
  (envelope_sum p q).tsum_eq

theorem value_product {T : ℂ} (hT : T ∈ w.common) :
    (p.product q hG).value T = p.value T * q.value T :=
  (hasSum_sum_range_mul_of_summable_norm (p.summable_norm hT) (q.summable_norm hT)).tsum_eq

theorem coeff_product (x : ℝ) :
    (p.product q hG).coeff x = ∑ a ∈ G.low (x+1), p.coeff a * q.coeff (x-a) := by
  have hh (a : ℝ) := hasSum_sum_range_mul_of_summable_norm
    (p.summable_part_norm a) (q.summable_part_norm (x-a))
  have h := hasSum_sum (s := G.low (x+1)) (fun a _ ↦ hh a)
  apply HasSum.tsum_eq
  refine h.congr_fun fun n ↦ ?_
  change Ser.coeff _ _ _ _ (∑ i ∈ Finset.range (n+1),
    Ser.product hG (p.toCore n i) (q.toCore n (n-i))) = _
  rw [map_sum,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Ser.coeff_product]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [p.coeff_toCore (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),q.coeff_toCore (Nat.sub_le n i)]

end Dulac.Recovery.Presentation
