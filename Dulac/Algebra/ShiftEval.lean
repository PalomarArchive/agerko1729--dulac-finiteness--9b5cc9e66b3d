module

public import Dulac.Algebra.UnitEvaluation

@[expose] public section

/-!
# Evaluating an extra parameter in a translated family

Absolute convergence permits exchanging the original Taylor index
with that of the translation. The additional argument is evaluated
at the original point.
-/

noncomputable section

open Filter Topology

namespace Dulac.Algebra

variable {n : ℕ} {A B : Region n} {G : Grids n} {r : ℝ}

theorem Region.translated_refines (hw : Real.pi / 2 < A.θ) (b : Point n) :
    (A.translated b).Refines A := by
  refine ⟨fun i => ?_, fun _ => le_rfl, Finset.Subset.rfl, ?_⟩
  · exact (show (A.core i).L ≤ (A.core i).L + ‖b‖ + 2 by linarith [norm_nonneg b]).trans
      (le_max_left _ _)
  change (A.θ + Real.pi / 2) / 2 ≤ A.θ
  linarith

namespace ShiftFamily

variable {e : ℂ → CPoint n} {s : ℝ}
  (h : ShiftFamily A B (fun z => e ((s : ℂ) * z))) (hs : 0 < s)
  (p : Param A G r) (hg : ∀ i, Generated (G i)) (v : Family B G r) (hv : v.cost ≤ p.ρ)

theorem cost_parameter (w : Family A G r) (k : ℕ) :
    ((h.parameter w hs).term k).cost = s⁻¹ ^ k * w.cost := by
  simp [parameter, Family.cost_scale, cost_coeff, Real.norm_of_nonneg hs.le]

def bothTerms (k l : ℕ) :=
  ((h.parameter (p.term l) hs).term k).product (v.pow hg l) hg

theorem cost_bothTerms (k l : ℕ) :
    (h.bothTerms hs p hg v k l).cost = s⁻¹ ^ k * ((p.term l).cost * v.cost ^ l) := by
  rw [bothTerms, Family.cost_product, cost_parameter, Family.cost_pow, mul_assoc]

include hv in
theorem summable_bothTerms (k : ℕ) : Summable (fun l => (h.bothTerms hs p hg v k l).cost) := by
  simp only [cost_bothTerms]
  exact (p.summable_radius v.cost_nonneg hv).mul_left _

def evalParameter : Param B G r where
  term k := Family.seriesSum (h.bothTerms hs p hg v k) (h.summable_bothTerms hs p hg v hv k) h.wide p.grows
  ρ := s / 2
  pos := half_pos hs
  summable := by
    have hf := (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (∑' l, (p.term l).cost * v.cost ^ l)
    refine hf.congr fun k => ?_
    simp only [Family.cost_seriesSum, cost_bothTerms, tsum_mul_left]
    rw [mul_comm (s⁻¹ ^ _), mul_assoc, ← mul_pow, ← mul_div_assoc, inv_mul_cancel₀ hs.ne']

theorem value_evalParameter {T : CPoint n} (hT : T ∈ B.common) {z : ℂ} (hz : ‖z‖ < s) :
    (h.evalParameter hs p hg v hv).value T z = p.value (T + e z) (v.value T) := by
  let u := fun l k => (h.bothTerms hs p hg v k l).value T * z ^ k
  let b := fun l => (p.term l).cost * v.cost ^ l
  have hb l : 0 ≤ b l := mul_nonneg (p.term l).cost_nonneg (pow_nonneg v.cost_nonneg l)
  let c := ‖z‖ / s
  have hc : 0 ≤ c := div_nonneg (norm_nonneg _) hs.le
  have hd := summable_geometric_of_lt_one hc ((div_lt_one hs).mpr hz)
  have hs' : Summable (fun a : ℕ × ℕ => b a.1 * c ^ a.2) := by
    refine (summable_prod_of_nonneg (f := fun a : ℕ × ℕ => b a.1 * c ^ a.2)
      (fun a => mul_nonneg (hb _) (pow_nonneg hc _))).mpr ⟨fun l => hd.mul_left (b l), ?_⟩
    simp only [tsum_mul_left]
    exact (p.summable_radius v.cost_nonneg hv).mul_right _
  have hu : Summable (Function.uncurry u) := by
    refine hs'.of_norm_bounded fun ⟨l, k⟩ => ?_
    change ‖(h.bothTerms hs p hg v k l).value T * z ^ k‖ ≤ b l * c ^ k
    rw [norm_mul, norm_pow]
    refine (mul_le_mul_of_nonneg_right ((h.bothTerms hs p hg v k l).norm_value hT)
      (pow_nonneg (norm_nonneg _) _)).trans_eq ?_
    rw [cost_bothTerms]
    simp only [b, c, div_eq_inv_mul, mul_pow]
    ring
  calc
    _ = ∑' k, ∑' l, u l k := by
      refine tsum_congr fun k => ?_
      simp only [evalParameter, Family.value_seriesSum _ _ _ _ hT, u, tsum_mul_right]
    _ = ∑' l, ∑' k, u l k := hu.tsum_comm
    _ = _ := by
      refine tsum_congr fun l => ?_
      rw [← h.value_parameter (p.term l) hs hT hz, Param.value, ← tsum_mul_right]
      refine tsum_congr fun k => ?_
      simp only [u, bothTerms, Family.value_product _ _ _ hT, Family.value_pow _ _ _ hT]
      ring

end ShiftFamily
end Dulac.Algebra
