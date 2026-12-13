module

public import Dulac.Algebra.Param

@[expose] public section

/-!
# Multiplication of ordinary parameter families

The coefficient sequence is the usual finite Cauchy convolution.
-/

noncomputable section

open Filter Topology
open scoped NNReal

namespace Dulac.Algebra

variable {n : ℕ} {A : Region n} {G : Grids n} {r : ℝ}

namespace Family

variable (p : ℕ → Family A G r)

def rangeSum : ℕ → Family A G r
  | 0 => (p 0).scale 0
  | k + 1 => (rangeSum k).plus (p k)

theorem cost_rangeSum (k : ℕ) : (rangeSum p k).cost = ∑ i ∈ Finset.range k, (p i).cost := by
  induction k with
  | zero => simp [rangeSum, cost_scale]
  | succ k ih => rw [rangeSum, cost_plus, Finset.sum_range_succ, ih]

theorem value_rangeSum (k : ℕ) {T : CPoint n} (hT : T ∈ A.common) :
    (rangeSum p k).value T = ∑ i ∈ Finset.range k, (p i).value T := by
  induction k with
  | zero => simp [rangeSum, value_scale]
  | succ k ih => rw [rangeSum, value_plus _ _ hT, Finset.sum_range_succ, ih]

end Family

namespace Param

variable (p q : Param A G r) (hg : ∀ i, Generated (G i))

def convolution (k : ℕ) : Family A G r :=
  Family.rangeSum (fun i => (p.term i).product (q.term (k - i)) hg) (k + 1)

theorem cauchy {K : Type*} [CommSemiring K] (a b : ℕ → K) (z : K) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), a i * b (k - i)) * z ^ k =
      ∑ i ∈ Finset.range (k + 1), (a i * z ^ i) * (b (k - i) * z ^ (k - i)) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : z ^ k = z ^ i * z ^ (k - i) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  rw [h]
  ring

def product : Param A G r where
  term := p.convolution q hg
  ρ := min p.ρ q.ρ
  pos := lt_min p.pos q.pos
  summable := by
    let ρ := min p.ρ q.ρ
    have h : 0 < ρ := lt_min p.pos q.pos
    have hp := p.summable_radius h.le (min_le_left _ _)
    have hq := q.summable_radius h.le (min_le_right _ _)
    refine (hasSum_sum_range_mul_of_summable_norm hp.norm hq.norm).summable.congr fun k => ?_
    rw [convolution, Family.cost_rangeSum]
    simp only [Family.cost_product]
    exact (cauchy (fun i => (p.term i).cost) (fun i => (q.term i).cost) ρ k).symm

theorem value_product {T : CPoint n} (hT : T ∈ A.common) {z : ℂ} (hz : ‖z‖ ≤ (p.product q hg).ρ) :
    (p.product q hg).value T z = p.value T z * q.value T z := by
  have hp := p.summable_norm hT (hz.trans (min_le_left _ _))
  have hq := q.summable_norm hT (hz.trans (min_le_right _ _))
  unfold value
  rw [← (hasSum_sum_range_mul_of_summable_norm hp hq).tsum_eq]
  refine tsum_congr fun k => ?_
  simp only [product, convolution, Family.value_rangeSum _ _ hT, Family.value_product _ _ _ hT]
  exact cauchy (fun i => (p.term i).value T) (fun i => (q.term i).value T) z k

end Param
end Dulac.Algebra
