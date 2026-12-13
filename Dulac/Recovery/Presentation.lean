module

public import Dulac.Recovery.Holomorphic
public import Dulac.Recovery.Shrinking

@[expose] public section

/-!
# Weighted sums

Definition 3.7, using a summable sequence of upper bounds on the summand
norms. Values outside a summand domain are immaterial. The estimates
are valid for *every* choice of majorant, including the supremum norms.
-/

noncomputable section

namespace Dulac.Recovery

universe u
variable (G : Grid) (w : Weights) (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- One presentation of a weighted sum. -/
structure Presentation where
  f : ℕ → ℂ → E
  bound : ℕ → ℝ
  norm_le : ∀ n T, T ∈ w.dom n → ‖f n T‖ ≤ bound n
  holo : ∀ n, DifferentiableOn ℂ (f n) (w.dom n)
  restriction : (n : ℕ) → Ser G (w.core n) E
  onCore : ∀ n (T : (w.core n).domain), f n T.val = Ser.point G (w.core n) E T (restriction n)
  summable : Summable (fun n ↦ w.rate ^ n * bound n)

namespace Presentation

variable {G w E} (p : Presentation G w E)

/-- Values of the sum, to be read on the common domain. -/
def value (T : ℂ) : E := ∑' n, p.f n T

/-- Weighted norm of the chosen majorant. -/
def cost : ℝ := ∑' n, w.rate ^ n * p.bound n

lemma bound_nonneg (n : ℕ) : 0 ≤ p.bound n := by
  have hx := w.common_subset n (w.real_mem_common (lt_add_one w.base.L))
  exact (norm_nonneg _).trans (p.norm_le _ _ hx)

lemma bound_le (n : ℕ) : p.bound n ≤ w.rate ^ n * p.bound n :=
  le_mul_of_one_le_left (p.bound_nonneg _) (one_le_pow₀ w.grows.le)

lemma summable_bound : Summable p.bound :=
  Summable.of_nonneg_of_le p.bound_nonneg p.bound_le p.summable

lemma restriction_le (n : ℕ) : ‖p.restriction n‖ ≤ p.bound n := by
  apply (BoundedContinuousFunction.norm_le (p.bound_nonneg n)).mpr
  intro T
  change ‖Ser.point _ _ _ T _‖ ≤ _
  rw [← p.onCore]
  exact p.norm_le n _ (w.core_subset_dom n T.property)

lemma summable_norm {T : ℂ} (hT : T ∈ w.common) : Summable (fun n ↦ ‖p.f n T‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ p.norm_le n T (w.common_subset n hT))
    p.summable_bound

theorem norm_value {T : ℂ} (hT : T ∈ w.common) : ‖p.value T‖ ≤ p.cost :=
  (norm_tsum_le_tsum_norm (p.summable_norm hT)).trans
    ((p.summable_norm hT).tsum_le_tsum (fun n ↦
      (p.norm_le n T (w.common_subset n hT)).trans (p.bound_le n)) p.summable)

variable [CompleteSpace E]

theorem holomorphic : DifferentiableOn ℂ p.value w.common :=
  Complex.differentiableOn_tsum_of_summable_norm p.summable_bound
    (fun n ↦ (p.holo n).mono (w.common_subset n)) w.isOpen_common
    (fun n T hT ↦ p.norm_le n T (w.common_subset n hT))

/-- The contribution of the nth summand at exponent `a`. -/
def part (a : ℝ) (n : ℕ) : E := Ser.coeff G (w.core n) E a (p.restriction n)

/-- Candidate coefficient (3.19). -/
def coeff (a : ℝ) : E := ∑' n, p.part a n

lemma coeff_outside {a : ℝ} (ha : a ∉ G.points) : p.coeff a = 0 := by
  simp [coeff,part,Ser.coeff_outside ha]

theorem part_bound (G : Grid) (w : Weights) (b : ℝ) (hb : 0 ≤ b) :
    ∃ K > (0:ℝ), ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
      (p : Presentation G w V) a, a < b → ∀ n, ‖p.part a n‖ ≤ K * (w.rate^n*p.bound n) := by
  obtain ⟨C,hc,hC⟩ := Ser.coeff_bound.{u} (b := b) w.base.pos G
  obtain ⟨D,hd,hD⟩ := w.exp_cost hb
  refine ⟨C*D,mul_pos hc hd,fun V _ _ _ p a ha n ↦ ?_⟩
  let d := w.core n
  have h : Real.exp (a*d.L) ≤ D*w.rate^n :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha.le d.Lpos.le)).trans (hD n)
  have hp := hC d le_rfl V (p.restriction n) a ha
  calc
    _ ≤ (C * Real.exp (a*d.L)) * ‖p.restriction n‖ := hp
    _ ≤ (C * Real.exp (a*d.L)) * p.bound n :=
      mul_le_mul_of_nonneg_left (p.restriction_le n) (by positivity)
    _ ≤ (C * (D * w.rate^n)) * p.bound n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hc.le) (p.bound_nonneg n)
    _ = _ := by ring

theorem summable_part_norm (a : ℝ) : Summable (fun n ↦ ‖p.part a n‖) := by
  obtain ⟨K,hk,h⟩ := part_bound.{u} G w (|a|+1) (by positivity)
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (h E p a ((le_abs_self _).trans_lt (lt_add_one _))) (p.summable.mul_left K)

theorem coeff_bound (G : Grid) (w : Weights) (b : ℝ) (hb : 0 ≤ b) :
    ∃ K > (0:ℝ), ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
      (p : Presentation G w V) a, a < b → ‖p.coeff a‖ ≤ K * p.cost := by
  obtain ⟨K,hk,h⟩ := part_bound.{u} G w b hb
  refine ⟨K,hk,fun V _ _ _ p a ha ↦ ?_⟩
  rw [cost,← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm (p.summable_part_norm a)).trans
    ((p.summable_part_norm a).tsum_le_tsum (h V p a ha) (p.summable.mul_left K))

end Presentation
end Dulac.Recovery
