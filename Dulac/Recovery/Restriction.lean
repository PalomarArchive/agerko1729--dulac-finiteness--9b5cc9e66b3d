module

public import Dulac.Recovery.Presentation
public import Dulac.Recovery.Naturality

@[expose] public section

/-!
# Restriction of weighted presentations

The inequalities of (3.42) imply inclusion of the summand domains,
summand cores, and common domain. Restriction commutes with bounded
linear maps on the coefficient space and with coefficient extraction.
-/

noncomputable section

open scoped NNReal

namespace Dulac.Recovery

/-- The geometric and weight conditions in (3.42). -/
structure Refinement (w v : Weights) : Prop where
  orders : w.orders ⊆ v.orders
  baseline : w.base.L ≤ v.base.L
  winding : w.base.κ ≤ v.base.κ
  angle : v.angle ≤ w.angle
  rate : v.rate ≤ w.rate

namespace Refinement

variable {w v : Weights}

theorem refl (w : Weights) : Refinement w w := ⟨by simp, le_rfl, le_rfl, le_rfl, le_rfl⟩

lemma shrink (h : Refinement w v) (n : ℕ) {a b : ℝ≥0} (hab : a ≤ b) :
    (v.shrink n b).domain ⊆ (w.shrink n a).domain := by
  refine (w.shrink n a).nested (d' := v.shrink n b) ?_ h.winding
  exact add_le_add h.baseline (mul_le_mul_of_nonneg_right (show (a:ℝ) ≤ b from hab)
    (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg n))))

lemma core (h : Refinement w v) (n : ℕ) : (v.core n).domain ⊆ (w.core n).domain :=
  h.shrink n (Finset.le_max' _ _ (h.orders (Finset.max'_mem w.orders w.nonempty)))

lemma dom (h : Refinement w v) (n : ℕ) : v.dom n ⊆ w.dom n := by
  intro z hz
  refine ⟨w.base.nested h.baseline h.winding hz.1,fun a ha ↦ ?_⟩
  exact (hz.2 a (h.orders ha)).imp
    (fun hx ↦ hx.trans_le (mul_le_mul_of_nonneg_right h.angle a.prop)) (fun hx ↦ h.shrink n le_rfl hx)

lemma common (h : Refinement w v) : v.common ⊆ w.common := by
  rw [v.common_eq,w.common_eq]
  exact Set.iInter_mono h.dom

end Refinement

namespace Presentation

variable {G H : Grid} {w v : Weights} {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [CompleteSpace F] (p : Presentation G w E) (A : E →L[ℂ] F)
  (hG : G.points ⊆ H.points) (h : Refinement w v)

omit [CompleteSpace F] in
lemma rate_bound (hr : v.rate ≤ w.rate) (n : ℕ) :
    v.rate^n * (‖A‖ * p.bound n) ≤ ‖A‖ * (w.rate^n * p.bound n) := by
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (zero_le_one.trans v.grows.le) hr _) (p.bound_nonneg _)) (norm_nonneg _)

/-- Coefficientwise application of a bounded linear map, simultaneously
restricting the domain and enlarging the exponent set. -/
def transport : Presentation H v F where
  f n z := A (p.f n z)
  bound n := ‖A‖ * p.bound n
  norm_le n z hz := A.le_opNorm_of_le (p.norm_le n z (h.dom n hz))
  holo n z hz := A.differentiableAt.comp_differentiableWithinAt z
    ((p.holo n).mono (h.dom n) z hz)
  restriction n := Ser.transport A hG (h.core n) (p.restriction n)
  onCore n z := by
    rw [Ser.point_transport]
    exact congrArg A (p.onCore n ⟨z.val,h.core n z.property⟩)
  summable := Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (pow_nonneg (zero_le_one.trans v.grows.le) n)
      (mul_nonneg (norm_nonneg _) (p.bound_nonneg n)))
    (p.rate_bound A h.rate) (p.summable.mul_left ‖A‖)

theorem cost_transport : (p.transport A hG h).cost ≤ ‖A‖ * p.cost := by
  simp only [cost,← tsum_mul_left]
  exact (p.transport A hG h).summable.tsum_le_tsum (p.rate_bound A h.rate) (p.summable.mul_left _)

variable [CompleteSpace E]

theorem value_transport {z : ℂ} (hz : z ∈ v.common) :
    (p.transport A hG h).value z = A (p.value z) :=
  (A.map_tsum (p.summable_norm (h.common hz)).of_norm).symm

theorem coeff_transport (x : ℝ) : (p.transport A hG h).coeff x = A (p.coeff x) := by
  simp only [coeff,part,transport,Ser.coeff_transport]
  exact (A.map_tsum (p.summable_part_norm x).of_norm).symm

end Presentation
end Dulac.Recovery
