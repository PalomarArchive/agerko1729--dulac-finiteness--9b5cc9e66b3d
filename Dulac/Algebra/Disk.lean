module

public import Dulac.Algebra.ParamEval

@[expose] public section

/-!
# Algebra of series on a fixed parameter disc

This retains an ordinary parameter while solving an implicit equation.
The norm used throughout is the sum of the weighted presentation
costs of the Taylor coefficients.
-/

noncomputable section

open Filter Topology

namespace Dulac.Algebra

variable {n : ℕ}

structure Disk (A : Region n) (G : Grids n) (r R : ℝ) extends Param A G r where
  radius : toParam.ρ = R

namespace Disk

variable {A : Region n} {G : Grids n} {r ρ : ℝ} (p q : Disk A G r ρ)

theorem sum_cost : Summable (fun k => (p.term k).cost * ρ ^ k) :=
  p.toParam.summable_radius (p.radius ▸ p.pos.le) p.radius.ge

include p in
theorem positive : 0 < ρ := p.radius ▸ p.pos

def cost := ∑' k, (p.term k).cost * ρ ^ k

theorem cost_nonneg : 0 ≤ p.cost :=
  tsum_nonneg fun k => mul_nonneg (p.term k).cost_nonneg (pow_nonneg p.positive.le _)

theorem norm_value {T : CPoint n} (hT : T ∈ A.common) {z : ℂ} (hz : ‖z‖ ≤ ρ) :
    ‖p.value T z‖ ≤ p.cost := by
  have hs := p.toParam.summable_norm hT (hz.trans p.radius.ge)
  refine (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun k => ?_) p.sum_cost)
  rw [norm_mul, norm_pow]
  exact mul_le_mul ((p.term k).norm_value hT) (pow_le_pow_left₀ (norm_nonneg _) hz k)
    (pow_nonneg (norm_nonneg _) k) (p.term k).cost_nonneg

def single (hρ : 0 < ρ) (k : ℕ) (f : Family A G r) : Disk A G r ρ where
  term i := if i = k then f else f.scale 0
  ρ := ρ
  pos := hρ
  summable := (hasSum_single k (fun i hi => by simp [hi, Family.cost_scale])).summable
  radius := rfl

@[simp] theorem cost_single (hρ : 0 < ρ) (k : ℕ) (f : Family A G r) :
    (single hρ k f).cost = f.cost * ρ ^ k := by
  rw [cost, tsum_eq_single k (fun i hi => by simp [single, hi, Family.cost_scale])]
  simp [single]

@[simp] theorem value_single (hρ : 0 < ρ) (k : ℕ) (f : Family A G r) (T : CPoint n) (z : ℂ) :
    (single hρ k f).value T z = f.value T * z ^ k := by
  rw [Param.value, tsum_eq_single k (fun i hi => by simp [single, hi, Family.value_scale])]
  simp [single]

def plus : Disk A G r ρ := ⟨p.toParam.plus q.toParam, by simp [Param.plus, p.radius, q.radius]⟩

theorem cost_plus : (p.plus q).cost = p.cost + q.cost := by
  simp only [cost, plus, Param.plus, Family.cost_plus, add_mul, p.sum_cost.tsum_add q.sum_cost]

theorem value_plus {T : CPoint n} (hT : T ∈ A.common) {z : ℂ} (hz : ‖z‖ ≤ ρ) :
    (p.plus q).value T z = p.value T z + q.value T z :=
  p.toParam.value_plus q.toParam hT (hz.trans (p.plus q).radius.ge)

variable (hg : ∀ i, Generated (G i))

def product : Disk A G r ρ := ⟨p.toParam.product q.toParam hg, by simp [Param.product, p.radius, q.radius]⟩

theorem value_product {T : CPoint n} (hT : T ∈ A.common) {z : ℂ} (hz : ‖z‖ ≤ ρ) :
    (p.product q hg).value T z = p.value T z * q.value T z :=
  p.toParam.value_product q.toParam hg hT (hz.trans (p.product q hg).radius.ge)

theorem cost_product : (p.product q hg).cost = p.cost * q.cost := by
  have h := hasSum_sum_range_mul_of_summable_norm p.sum_cost.norm q.sum_cost.norm
  unfold cost
  rw [← h.tsum_eq]
  refine tsum_congr fun k => ?_
  simp only [product, Param.product, Param.convolution, Family.cost_rangeSum, Family.cost_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [show ρ ^ k = ρ ^ i * ρ ^ (k - i) by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]]
  ring

def const (p : Disk A G r ρ) (hg : ∀ i, Generated (G i)) (u : ℂ) : Disk A G r ρ :=
  single p.positive 0 (Family.const hg p.wide p.grows u)

@[simp] theorem cost_const (u : ℂ) : (p.const hg u).cost = ‖u‖ := by simp [const]

@[simp] theorem value_const (u : ℂ) (T : CPoint n) (z : ℂ) : (p.const hg u).value T z = u := by simp [const]

def pow : ℕ → Disk A G r ρ
  | 0 => p.const hg 1
  | l + 1 => (pow l).product p hg

theorem cost_pow (l : ℕ) : (p.pow hg l).cost = p.cost ^ l := by
  induction l with
  | zero => simp [pow]
  | succ l ih => rw [pow, cost_product, ih, pow_succ]

theorem value_pow (l : ℕ) {T : CPoint n} (hT : T ∈ A.common) {z : ℂ} (hz : ‖z‖ ≤ ρ) :
    (p.pow hg l).value T z = p.value T z ^ l := by
  induction l with
  | zero => simp [pow]
  | succ l ih => rw [pow, value_product _ _ _ hT hz, ih, pow_succ]

end Disk
end Dulac.Algebra
