module

public import Dulac.Trajectory
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Local separation in a cone

Near a zero with distinct real eigenvalues we can order the diagonal
coordinates so that the first eigenvalue lies strictly above both the
second eigenvalue and zero, or strictly below both. In the cone where
the first coordinate difference dominates the second, the derivative of
the difference of squared gaps between two solutions cannot vanish.
-/

namespace Dulac

open Set Filter
open scoped Topology NNReal

/-- A two-point condition in the cone of horizontally separated pairs. -/
def ConeSeparation (X : Plane → Plane) (U : Set Plane) : Prop :=
  ∀ p ∈ U, ∀ q ∈ U, (p.2 - q.2)^2 < (p.1 - q.1)^2 →
    (p.1 - q.1) * ((X p).1 - (X q).1) ≠ (p.2 - q.2) * ((X p).2 - (X q).2)

private theorem positive_cone_bound {a b : ℝ} (ha : 0 < a) (hb : b < a) :
    ∃ k : ℝ, 0 < k ∧ ∀ x y : ℝ, y^2 < x^2 → k * x^2 ≤ a * x^2 - b * y^2 := by
  let k := min a (a - b)
  refine ⟨k, lt_min ha (sub_pos.mpr hb), ?_⟩
  intro x y hxy
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left a (a - b)) (sub_nonneg.mpr hxy.le)
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right a (a - b)) (sq_nonneg y)
  calc
    k * x^2 = k * (x^2 - y^2) + k * y^2 := by ring
    _ ≤ a * (x^2 - y^2) + (a - b) * y^2 := add_le_add h₁ h₂
    _ = a * x^2 - b * y^2 := by ring

private theorem cone_bound {a b : ℝ} (h : (0 < a ∧ b < a) ∨ (a < 0 ∧ a < b)) :
    ∃ k : ℝ, 0 < k ∧ ∀ x y : ℝ, y^2 < x^2 → k * x^2 ≤ |a * x^2 - b * y^2| := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨k, hk, he⟩ := positive_cone_bound ha hb
    exact ⟨k, hk, fun x y hxy => (he x y hxy).trans (le_abs_self _)⟩
  · obtain ⟨k, hk, he⟩ := positive_cone_bound (neg_pos.mpr ha) (neg_lt_neg hb)
    refine ⟨k, hk, fun x y hxy => ?_⟩
    calc
      _ ≤ -a * x^2 - -b * y^2 := he x y hxy
      _ = -(a * x^2 - b * y^2) := by ring
      _ ≤ |a * x^2 - b * y^2| := neg_le_abs _

private theorem separated_of_estimate {k a b x y u v : ℝ} (hk : 0 < k) (hxy : y^2 < x^2)
    (hbound : k * x^2 ≤ |a * x^2 - b * y^2|)
    (hu : |u - a * x| ≤ (k / 4) * |x|) (hv : |v - b * y| ≤ (k / 4) * |x|) :
    x * u ≠ y * v := by
  intro he
  have hx : 0 < x^2 := (sq_nonneg _).trans_lt hxy
  have h : |a * x^2 - b * y^2| ≤ k * x^2 / 2 := by
    calc
      _ = |y * (v - b * y) - x * (u - a * x)| := by congr 1; linarith
      _ ≤ |y * (v - b * y)| + |x * (u - a * x)| := abs_sub _ _
      _ ≤ |x| * (k / 4 * |x|) + |x| * (k / 4 * |x|) := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul (sq_lt_sq.mp hxy).le hv (abs_nonneg _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
      _ = k * |x|^2 / 2 := by ring
      _ = k * x^2 / 2 := by rw [sq_abs]
  exact (half_lt_self (mul_pos hk hx)).not_ge (hbound.trans h)

/-- Strict differentiability gives the necessary uniform estimate
even for two points that are very close to each other. -/
theorem exists_coneSeparation {X : Plane → Plane} {x : Plane} {L : Plane →L[ℝ] Plane}
    (hX : HasStrictFDerivAt X L x) {a b : ℝ} (hL : ∀ v, L v = (a * v.1, b * v.2))
    (h : (0 < a ∧ b < a) ∨ (a < 0 ∧ a < b)) :
    ∃ U ∈ 𝓝 x, ConeSeparation X U := by
  obtain ⟨k, hk, hb⟩ := cone_bound h
  have hpos : 0 < k / 4 := div_pos hk (by norm_num)
  let c : ℝ≥0 := ⟨k / 4, hpos.le⟩
  obtain ⟨U, hU, he⟩ := hX.approximates_deriv_on_nhds (c := c) (Or.inr hpos)
  refine ⟨U, hU, ?_⟩
  intro p hp q hq hxy
  have he' := he p hp q hq
  simp only [hL, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs,
    max_eq_left (sq_lt_sq.mp hxy).le, max_le_iff] at he'
  exact separated_of_estimate hk hxy (hb _ _ hxy) he'.1 he'.2

end Dulac
