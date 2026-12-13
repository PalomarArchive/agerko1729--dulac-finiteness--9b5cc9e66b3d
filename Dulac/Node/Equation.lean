module

public import Dulac.Node.FibreSeries

@[expose] public section

/-!
# The normalization equation

The convergent Cauchy product in the fibre variable converts the
channel equations into the differential equation for the actual
analytic normalization.
-/

noncomputable section

open Filter Topology Metric

namespace Dulac.Node

variable {q : ℕ → ℂ} {y : ℂ}

theorem hasSum_series (hq : ∀ n, ‖q n‖ ≤ 2) (hy : ‖y‖ ≤ 1 / 2) :
    HasSum (fun n => q n * y ^ n) (series q y) := by
  apply Summable.hasSum
  refine (summable_geo.mul_left 2).of_norm_bounded fun n => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul (hq n) (pow_le_pow_left₀ (norm_nonneg _) hy n) (by positivity) (by norm_num)

theorem hasSum_derivative (hq : ∀ n, ‖q n‖ ≤ 2) (hy : ‖y‖ < 1 / 2) :
    HasSum (fun n => q n * ((n : ℂ) * y ^ (n - 1))) (deriv (series q) y) := by
  have hd := Complex.hasSum_deriv_of_summable_norm (F := fun n z => q n * z ^ n)
    (summable_geo.mul_left 2) (fun _ => by fun_prop) isOpen_ball
    (fun n z hz => by
      rw [norm_mul, norm_pow]
      exact mul_le_mul (hq n) (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz).le n)
        (by positivity) (by norm_num)) (mem_ball_zero_iff.mpr hy)
  exact hd.congr_fun fun n => ((hasDerivAt_pow n y).const_mul (q n)).deriv.symm

theorem hasSum_slopes (hq : ∀ n, ‖q n‖ ≤ 2) (hy : ‖y‖ < 1 / 2) :
    HasSum (fun n => slopes q n * y ^ n) (deriv (series q) y) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_derivative hq hy)
  simpa [slopes, mul_left_comm, mul_assoc] using h

theorem hasSum_shift (hq : ∀ n, ‖q n‖ ≤ 2) (hy : ‖y‖ < 1 / 2) :
    HasSum (fun n => (shift n : ℂ) * q n * y ^ n) (y * deriv (series q) y - series q y) := by
  refine (((hasSum_derivative hq hy).mul_left y).sub (hasSum_series hq hy.le)).congr_fun fun n => ?_
  cases n with
  | zero => simp [shift]
  | succ n => simp [shift, pow_succ]; ring

theorem hasSum_feed {b : ℕ → ℂ} (hb : Summable (fun n => b n * y ^ n)) (hq : ∀ n, ‖q n‖ ≤ 2)
    (hy : ‖y‖ < 1 / 2) :
    HasSum (fun n => feed b q n * y ^ n) (series b y * deriv (series q) y) := by
  have hs := hasSum_slopes hq hy
  have hp := hasSum_sum_range_mul_of_summable_norm hb.norm hs.summable.norm
  rw [hs.tsum_eq] at hp
  refine hp.congr_fun fun n => ?_
  rw [feed, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have he : y ^ n = y ^ j * y ^ (n - j) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  rw [he]
  unfold slopes channel
  ring

namespace Data

variable (D : Data) {x : ℂ}

theorem hasSum_x (hx : x ∈ D.A.common) (hy : ‖y‖ ≤ 1 / 2) :
    HasSum (fun n => deriv (D.coeff n) x * y ^ n) (deriv (fun x => D.phi x y) x) := by
  have h := Complex.hasSum_deriv_of_summable_norm (F := fun n x => D.coeff n x * y ^ n)
    (summable_geo.mul_left 2) (fun n => (D.solution n).diff.mul_const _) D.A.isOpen_common
    (fun n z hz => by
      rw [norm_mul, norm_pow]
      exact mul_le_mul (D.norm_coeff n hz) (pow_le_pow_left₀ (norm_nonneg _) hy n)
        (by positivity) (by norm_num)) hx
  exact h.congr_fun fun n => (((D.solution n).diff.differentiableAt
    (D.A.isOpen_common.mem_nhds hx)).hasDerivAt.mul_const _).deriv.symm

theorem summable_weights (hx : x ∈ D.A.common) (hy : ‖y‖ ≤ 1 / 2) :
    Summable (fun n => D.weights x n * y ^ n) := by
  have hb (n) : (D.b n).bound ≤ D.M := (Finset.single_le_sum (fun j _ => (D.b j).nonneg)
    (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans (D.majorant _)
  refine (summable_geo.mul_left D.M).of_norm_bounded fun n => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul (((D.b n).norm_le _ (Or.inl hx)).trans (hb n))
    (pow_le_pow_left₀ (norm_nonneg _) hy n) (by positivity) D.majorant_nonneg

theorem equation (hx : x ∈ D.A.common) (hy : ‖y‖ < 1 / 2) :
    x ^ (D.A.k + 1) * deriv (fun x => D.phi x y) x +
      (((D.a : ℂ) + D.E.f x) * y + x ^ (D.A.k + 1) * series (D.weights x) y) * deriv (D.phi x) y =
      ((D.a : ℂ) + D.E.f x) * D.phi x y := by
  let X := x ^ (D.A.k + 1)
  let P := (D.a : ℂ) + D.E.f x
  let q := fun n => D.coeff n x
  have hb (n : ℕ) : ‖q n‖ ≤ 2 := D.norm_coeff n hx
  have hu := (D.hasSum_x hx hy.le).mul_left X
  have hv := ((hasSum_shift hb hy).mul_left (-P)).sub
    ((hasSum_feed (D.summable_weights hx hy.le) hb hy).mul_left X)
  have he : X * deriv (fun x => D.phi x y) x = -P * (y * deriv (D.phi x) y - D.phi x y) -
      X * (series (D.weights x) y * deriv (D.phi x) y) := by
    refine hu.unique (hv.congr_fun fun n => ?_)
    have h := D.solution_eq n hx
    change X * deriv (D.coeff n) x + (D.eigen n : ℂ) * q n =
      -(shift n : ℂ) * D.E.f x * q n - X * feed (D.weights x) q n at h
    rw [eigen, Complex.ofReal_mul] at h
    unfold P
    linear_combination y ^ n * h
  unfold X P at he
  linear_combination he

end Data
end Dulac.Node
