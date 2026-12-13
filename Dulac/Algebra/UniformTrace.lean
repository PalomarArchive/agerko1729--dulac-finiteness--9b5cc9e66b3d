module

public import Dulac.Algebra.Powers

@[expose] public section

/-!
# Uniform trace on product cores

Each function in the product-core closure converges to its constant
coefficient uniformly as the real parts of all logarithms increase.
-/

noncomputable section

open Filter Topology
open scoped NNReal

namespace Dulac.Algebra

variable {n : ℕ}

@[simp] theorem liftPower_zero (T : CPoint n) : liftPower 0 T = 1 := by
  simp [liftPower, Recovery.power]

theorem norm_liftPower (α : Exponent n) (T : CPoint n) :
    ‖liftPower α T‖ = Real.exp (-mass α (re T)) := by
  rw [liftPower_exp, Complex.norm_exp, Complex.neg_re, linearSum_re]

theorem liftPower_small {α : Exponent n} (hα : α ≠ 0) (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, ∀ T : CPoint n, (∀ i, M ≤ (T i).re) → ‖z * liftPower α T‖ < ε := by
  have hp : 0 < ∑ i, (α i : ℝ) := by
    obtain ⟨j, hj⟩ : ∃ j, α j ≠ 0 := by
      by_contra! h
      exact hα (funext h)
    exact Finset.sum_pos' (fun i _ => (α i).property) ⟨j, Finset.mem_univ _, NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hj)⟩
  have ht := (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hp))).const_mul ‖z‖
  rw [mul_zero] at ht
  obtain ⟨M, hM⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨M, fun T hT => ?_⟩
  rw [norm_mul, norm_liftPower]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg z)) hM
  change -mass α (re T) ≤ -(∑ i, (α i : ℝ)) * M
  rw [neg_mul, neg_le_neg_iff, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hT i) (α i).property

namespace ProductSer

variable {A : Region n} {G : Grids n}

theorem norm_constant_le (f : ProductSer A G) : ‖full A G 0 0 f‖ ≤ ‖f‖ := by
  refine le_of_tendsto (expands 0 f).tendsto.norm ?_
  filter_upwards [A.eventually_base 0] with x hx
  rw [values_of_mem _ _ _ hx]
  exact norm_point _ _ _ _

theorem uniform_trace (f : ProductSer A G) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ T : A.base, (∀ i, M ≤ (T.val i).re) →
      dist (point A G T f) (full A G 0 0 f) < ε := by
  let P := fun f : ProductSer A G => ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ T : A.base,
    (∀ i, M ≤ (T.val i).re) → dist (point A G T f) (full A G 0 0 f) < ε
  refine term_induction (P := P) ?_ ?_ ?_ ?_ f
  · refine closure_subset_iff_isClosed.mp fun f hf ε hε => ?_
    obtain ⟨g, hg, hd⟩ := Metric.mem_closure_iff.mp hf (ε / 3) (by positivity)
    obtain ⟨M, hM⟩ := hg _ (show 0 < ε / 3 by positivity)
    refine ⟨M, fun T hT => ?_⟩
    have h₁ : dist (point A G T f) (point A G T g) ≤ dist f g := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact norm_point _ _ _ _
    have h₂ : dist (full A G 0 0 g) (full A G 0 0 f) ≤ dist f g := by
      rw [dist_comm, dist_eq_norm, dist_eq_norm, ← map_sub]
      exact norm_constant_le _
    linarith [hM T hT, dist_triangle (point A G T f) (point A G T g) (full A G 0 0 f),
      dist_triangle (point A G T g) (full A G 0 0 g) (full A G 0 0 f)]
  · intro ε hε
    exact ⟨0, fun _ _ => by simpa using hε⟩
  · intro f g hf hg ε hε
    obtain ⟨M, hM⟩ := hf _ (half_pos hε)
    obtain ⟨N, hN⟩ := hg _ (half_pos hε)
    refine ⟨max M N, fun T hT => ?_⟩
    rw [map_add, map_add]
    refine (dist_add_add_le _ _ _ _).trans_lt ?_
    linarith [hM T (fun i => (le_max_left _ _).trans (hT i)),
      hN T (fun i => (le_max_right _ _).trans (hT i))]
  · intro α z ε hε
    by_cases h : α.val = 0
    · exact ⟨0, fun _ _ => by simpa [full_term, h, phases_zero] using hε⟩
    obtain ⟨M, hM⟩ := liftPower_small h z hε
    refine ⟨M, fun T hT => ?_⟩
    rw [point_term, full_term, ite_eq_right (Ne.symm h), dist_zero_right]
    exact hM _ hT

end ProductSer
end Dulac.Algebra
