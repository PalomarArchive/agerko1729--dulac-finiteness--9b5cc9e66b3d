module

public import Dulac.Algebra.Calculus

@[expose] public section

/-!
# An ordinary scalar parameter

Parameter coefficients have presentations on one set of independent
domains and a common positive radius of absolute cost convergence.
-/

noncomputable section

open Filter Topology Metric
open scoped NNReal

namespace Dulac.Algebra

variable {n : ℕ}

structure Param (A : Region n) (G : Grids n) (r : ℝ) where
  term : ℕ → Family A G r
  ρ : ℝ
  pos : 0 < ρ
  summable : Summable (fun k => (term k).cost * ρ ^ k)

namespace Param

variable {A B : Region n} {G H : Grids n} {r s : ℝ} (p q : Param A G r)

include p in
theorem wide : Real.pi / 2 < A.θ := (p.term 0).wide
include p in
theorem grows : 1 < r := (p.term 0).grows

def value (T : CPoint n) (z : ℂ) : ℂ := ∑' k, (p.term k).value T * z ^ k

def values (d : Point n) (x : Point n) : ℂ → ℂ := p.value (Region.coords d x)

theorem summable_radius {ρ : ℝ} (hp : 0 ≤ ρ) (h : ρ ≤ p.ρ) :
    Summable (fun k => (p.term k).cost * ρ ^ k) :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (p.term k).cost_nonneg (pow_nonneg hp _))
    (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp h _) (p.term k).cost_nonneg) p.summable

theorem summable_norm {T : CPoint n} (hT : T ∈ A.common) {z : ℂ} (hz : ‖z‖ ≤ p.ρ) :
    Summable (fun k => ‖(p.term k).value T * z ^ k‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) p.summable
  rw [norm_mul, norm_pow]
  exact mul_le_mul ((p.term k).norm_value hT) (pow_le_pow_left₀ (norm_nonneg z) hz k)
    (pow_nonneg (norm_nonneg z) k) (p.term k).cost_nonneg

@[simp] theorem value_zero (T : CPoint n) : p.value T 0 = (p.term 0).value T := by
  rw [value, tsum_eq_single 0 (fun k hk => by rw [zero_pow hk, mul_zero])]
  simp

theorem hasDerivAt {T : CPoint n} (hT : T ∈ A.common) :
    HasDerivAt (p.value T) ((p.term 1).value T) 0 := by
  let a : FormalMultilinearSeries ℂ ℂ ℂ := fun k =>
    ContinuousMultilinearMap.mkPiRing ℂ _ ((p.term k).value T)
  have hcoeff (k : ℕ) : a.coeff k = (p.term k).value T := by
    change a k (fun _ => 1) = _
    simp [a]
  have h : HasFPowerSeriesAt (p.value T) a 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [ball_mem_nhds 0 p.pos] with z hz
    rw [zero_add]
    exact (p.summable_norm hT (mem_ball_zero_iff.mp hz).le).of_norm.hasSum.congr_fun
      fun k => by rw [smul_eq_mul, hcoeff, mul_comm]
  rw [← hcoeff]
  exact h.hasDerivAt

def restrict (hB : Region.Refines B A) (hθ : Real.pi / 2 < B.θ) (hG : GridSubset G H)
    (hs : 1 < s) (hle : s ≤ r) : Param B H s where
  term k := (p.term k).restrict hB hθ hG hs hle
  ρ := p.ρ
  pos := p.pos
  summable := Summable.of_nonneg_of_le
    (fun _ => mul_nonneg (Family.cost_nonneg _) (pow_nonneg p.pos.le _))
    (fun k => mul_le_mul_of_nonneg_right ((p.term k).cost_restrict _ _ _ _ _) (pow_nonneg p.pos.le _))
    p.summable

def lift (v : Family A G r) : Param A G r where
  term k := if k = 0 then v else v.scale 0
  ρ := 1
  pos := zero_lt_one
  summable := (hasSum_single 0 (fun k hk => by simp [hk, Family.cost_scale])).summable

@[simp] theorem value_lift (v : Family A G r) (T : CPoint n) (z : ℂ) : (lift v).value T z = v.value T := by
  rw [value, tsum_eq_single 0 (fun k hk => by simp [lift, hk, Family.value_scale])]
  simp [lift]

def plus : Param A G r where
  term k := (p.term k).plus (q.term k)
  ρ := min p.ρ q.ρ
  pos := lt_min p.pos q.pos
  summable := by
    have h := lt_min p.pos q.pos
    simpa only [Family.cost_plus, add_mul] using
      (p.summable_radius h.le (min_le_left _ _)).add (q.summable_radius h.le (min_le_right _ _))

theorem value_plus {T : CPoint n} (hT : T ∈ A.common) {z : ℂ} (hz : ‖z‖ ≤ (p.plus q).ρ) :
    (p.plus q).value T z = p.value T z + q.value T z := by
  simp only [value, plus, Family.value_plus _ _ hT, add_mul]
  exact (p.summable_norm hT (hz.trans (min_le_left _ _))).of_norm.tsum_add
    (q.summable_norm hT (hz.trans (min_le_right _ _))).of_norm

variable (hg : ∀ i, Generated (G i))

include hg in
theorem eval (v : Family A G r) (hv : v.cost ≤ p.ρ) : ∃ w : Family A G r,
    w.cost = (∑' k, (p.term k).cost * v.cost ^ k) ∧
      ∀ T ∈ A.common, w.value T = p.value T (v.value T) := by
  let b := fun k => (p.term k).product (v.pow hg k) hg
  have hc (k) : (b k).cost = (p.term k).cost * v.cost ^ k := by simp [b, Family.cost_product, Family.cost_pow]
  have hs : Summable (fun k => (b k).cost) := by
    simp only [hc]; exact p.summable_radius v.cost_nonneg hv
  refine ⟨Family.seriesSum b hs p.wide p.grows, ?_, fun T hT => ?_⟩
  · simp [Family.cost_seriesSum, hc]
  rw [Family.value_seriesSum _ _ _ _ hT]
  exact tsum_congr fun k => by simp [b, Family.value_product _ _ _ hT, Family.value_pow _ _ _ hT]

end Param
end Dulac.Algebra
