module

public import Dulac.Node.Equation

@[expose] public section

/-!
# Uniform fibre estimates

One scalar majorant controls the deviation of the normalization
from the identity and that of its derivative from one.
-/

noncomputable section

open Filter Topology

namespace Dulac.Node.Data

variable (D : Data)

def errorTerm (x : ℂ) (n : ℕ) := ‖D.coeff n x - seed n‖ * (4 * geo n)
def error (x : ℂ) := ∑' n, D.errorTerm x n

theorem norm_seed (n : ℕ) : ‖seed n‖ ≤ 1 := by unfold seed; split <;> simp

theorem nonneg_errorTerm (x : ℂ) (n : ℕ) : 0 ≤ D.errorTerm x n := by unfold errorTerm geo; positivity

theorem errorTerm_le {x : ℂ} (hx : x ∈ D.A.common) (n : ℕ) : ‖D.errorTerm x n‖ ≤ 12 * geo n := by
  rw [Real.norm_of_nonneg (D.nonneg_errorTerm x n)]
  have h := (norm_sub_le _ _).trans (add_le_add (D.norm_coeff n hx) (norm_seed n))
  exact (mul_le_mul_of_nonneg_right h (show 0 ≤ 4 * geo n by unfold geo; positivity)).trans_eq (by ring)

theorem error_tendsto : Tendsto D.error (𝓝[D.A.common] 0) (𝓝 0) := by
  have h (n) : Tendsto (fun x => D.errorTerm x n) (𝓝[D.A.common] 0) (𝓝 0) := by
    simpa [errorTerm] using (((D.trace_coeff n).sub_const (seed n)).norm.mul_const (4 * geo n))
  have hb : ∀ᶠ x in 𝓝[D.A.common] 0, ∀ n, ‖D.errorTerm x n‖ ≤ 12 * geo n := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact D.errorTerm_le hx
  have ht := tendsto_tsum_of_dominated_convergence (summable_geo.mul_left 12) h hb
  rw [tsum_zero] at ht
  exact ht

theorem error_bound {x : ℂ} (hx : x ∈ D.A.common) {g : ℕ → ℂ} {z : ℂ}
    (hs : HasSum (fun n => D.coeff n x * g n) z) (hg : ∀ n, ‖g n‖ ≤ 4 * geo n) :
    ‖z - g 1‖ ≤ D.error x := by
  have he : HasSum (fun n => seed n * g n) (g 1) := by
    have ht := hasSum_single (f := fun n => seed n * g n) 1 (fun n hn => by simp [seed, hn])
    simpa [seed] using ht
  have ht := hs.sub he
  have hu := (summable_geo.mul_left 12).of_norm_bounded (D.errorTerm_le hx)
  rw [← ht.tsum_eq]
  refine (norm_tsum_le_tsum_norm ht.summable.norm).trans (ht.summable.norm.tsum_le_tsum (fun n => ?_) hu)
  rw [← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hg n) (norm_nonneg _)

theorem near {x y : ℂ} (hx : x ∈ D.A.common) (hy : ‖y‖ ≤ 1 / 4) : ‖D.phi x y - y‖ ≤ D.error x := by
  have hl : ‖y‖ < 1 / 2 := hy.trans_lt (by norm_num)
  have h := D.error_bound hx (g := fun n => y ^ n) (hasSum_series (fun n => D.norm_coeff n hx) hl.le)
    (fun n => by
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) hl.le _).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num)))
  simpa [phi] using h

theorem near_deriv {x y : ℂ} (hx : x ∈ D.A.common) (hy : ‖y‖ ≤ 1 / 4) :
    ‖deriv (D.phi x) y - 1‖ ≤ D.error x := by
  have hl : ‖y‖ < 1 / 2 := hy.trans_lt (by norm_num)
  have ht (n : ℕ) : ‖(n : ℂ) * y ^ (n - 1)‖ ≤ 4 * geo n := by
    rw [norm_mul, Complex.norm_natCast, norm_pow]
    have h := Algebra.Param.speed_le (norm_nonneg y) (show (0 : ℝ) < 1 / 2 by norm_num)
      (show ‖y‖ ≤ (1 / 2) / 2 by linarith) n
    norm_num only [show (2 : ℝ) / (1 / 2) = 4 by norm_num] at h
    exact h
  have h := D.error_bound hx (hasSum_derivative (fun n => D.norm_coeff n hx) hl) ht
  simp only [Nat.cast_one, Nat.sub_self, pow_zero, mul_one] at h
  exact h

end Dulac.Node.Data
