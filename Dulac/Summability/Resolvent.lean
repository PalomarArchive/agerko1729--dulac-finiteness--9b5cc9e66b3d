module

public import Dulac.Summability.Product
public import Dulac.Summability.SegmentBound

@[expose] public section

/-!
# Scalar resolvent in the directional algebra

For every nonzero real eigenvalue sufficiently far from zero the
inverse of the differential operator acts without any change in
domain or rate. The uniform bound is inversely proportional to the
absolute value of the eigenvalue.
-/

noncomputable section

open Filter Topology

namespace Dulac.Summability

variable {A : Domain} {r : ℝ}

theorem Family.hasSum_op_seriesSum {ι : Type*} (p : ι → Family A r) (hp : Summable (fun i => (p i).cost))
    (hr : 1 < r) (a : ℝ) {x : ℂ} (hx : x ∈ A.common) :
    HasSum (fun i => A.op a (p i).value x) (A.op a (Family.seriesSum p hp hr).value x) :=
  ((Family.hasSum_deriv_seriesSum p hp hr hx).mul_left _).add ((Family.hasSum_value_seriesSum p hp hr hx).mul_left _)

namespace Domain

variable (A : Domain)

def price (r t : ℝ) := (4 / A.a * r) / (1 - r * Real.exp (-A.damping t))

theorem grade_lt_one {t : ℝ} (h : r < Real.exp (A.damping t)) : r * Real.exp (-A.damping t) < 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
  exact h

theorem price_pos {t : ℝ} (hr : 1 < r) (h : r < Real.exp (A.damping t)) : 0 < A.price r t :=
  div_pos (mul_pos (div_pos (by norm_num) A.pos) (zero_lt_one.trans hr)) (sub_pos.mpr (A.grade_lt_one h))

theorem price_le {t s : ℝ} (hr : 1 < r) (h : r < Real.exp (A.damping t)) (hle : t ≤ s) :
    A.price r s ≤ A.price r t := by
  have hL := sub_pos.mpr (A.grade_lt_one h)
  have h₁ := A.pos
  unfold price
  gcongr
  exact A.damping_mono hle

variable {a : ℝ} (ha : a ≠ 0) (hr : 1 < r) (h : r < Real.exp (A.damping |a|))
  {i : ℕ} (p : Piece (A.dom i))

def grade (j : ℕ) : Family A r := Family.single hr (i + j + 1) (A.segmentPiece ha p j)

include h in
theorem sum_grade : HasSum (fun j => (A.grade ha hr p j).cost) (A.price r |a| / |a| * (r ^ i * p.bound)) := by
  have hs := (hasSum_geometric_of_lt_one (mul_nonneg (zero_lt_one.trans hr).le (Real.exp_pos _).le)
    (A.grade_lt_one h)).mul_left (4 / A.a * r / |a| * (r ^ i * p.bound))
  have he : 4 / A.a * r / |a| * (r ^ i * p.bound) * (1 - r * Real.exp (-A.damping |a|))⁻¹ =
      A.price r |a| / |a| * (r ^ i * p.bound) := by unfold price; ring
  rw [he] at hs
  refine hs.congr_fun fun j => ?_
  rw [grade, Family.cost_single, pow_succ, pow_add, mul_pow]
  unfold segmentPiece
  ring

def solveTerm : Family A r :=
  Family.seriesSum (A.grade ha hr p) (A.sum_grade ha hr h p).summable hr

theorem cost_solveTerm : (A.solveTerm ha hr h p).cost = A.price r |a| / |a| * (r ^ i * p.bound) := by
  rw [solveTerm, Family.cost_seriesSum, (A.sum_grade ha hr h p).tsum_eq]

theorem op_solveTerm {x : ℂ} (hx : x ∈ A.common) : A.op a (A.solveTerm ha hr h p).value x = p.f x := by
  let f := fun j : ℕ => A.integrand (A.ray a) a p.f x j
  have hs : HasSum (fun j => f j - f (j + 1)) (A.op a (A.solveTerm ha hr h p).value x) := by
    refine (Family.hasSum_op_seriesSum (A.grade ha hr p) (A.sum_grade ha hr h p).summable hr a hx).congr_fun
      fun j => ?_
    rw [grade, Family.value_single]
    simp only [f, Nat.cast_add, Nat.cast_one]
    exact (A.segment_equation (A.ray_ok a) a p j (Or.inl hx)).2.symm
  have ht := hs.tendsto_sum_nat
  simp only [Finset.sum_range_sub'] at ht
  have hl := (A.endpoint_limit ha p hx).const_sub (f 0)
  rw [sub_zero] at hl
  have he := tendsto_nhds_unique ht hl
  simpa [f] using he

end Domain

namespace Family

variable (p : Family A r) {a : ℝ} (ha : a ≠ 0) (h : r < Real.exp (A.damping |a|))

theorem sum_solveTerm : HasSum (fun i => (A.solveTerm ha p.grows h (p.term i)).cost) (A.price r |a| / |a| * p.cost) := by
  simp only [Domain.cost_solveTerm]
  exact p.summable.hasSum.mul_left _

def solve : Family A r :=
  seriesSum (fun i => A.solveTerm ha p.grows h (p.term i)) (p.sum_solveTerm ha h).summable p.grows

theorem cost_solve : (p.solve ha h).cost = A.price r |a| / |a| * p.cost := by
  rw [solve, cost_seriesSum, (p.sum_solveTerm ha h).tsum_eq]

theorem op_solve {x : ℂ} (hx : x ∈ A.common) : A.op a (p.solve ha h).value x = p.value x := by
  have hs := hasSum_op_seriesSum (fun i => A.solveTerm ha p.grows h (p.term i))
    (p.sum_solveTerm ha h).summable p.grows a hx
  simp only [Domain.op_solveTerm _ _ _ _ _ hx] at hs
  exact hs.tsum_eq.symm

theorem exists_solve {b a : ℝ} (hb : 0 < b) (h : r < Real.exp (A.damping b)) (hle : b ≤ |a|) :
    ∃ q : Family A r, q.cost ≤ A.price r b / |a| * p.cost ∧ ∀ x ∈ A.common, A.op a q.value x = p.value x := by
  have ha := abs_pos.mp (hb.trans_le hle)
  have hr := h.trans_le (Real.exp_le_exp.mpr (A.damping_mono hle))
  refine ⟨p.solve ha hr, ?_, fun _ hx => p.op_solve ha hr hx⟩
  rw [cost_solve]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (A.price_le p.grows h hle) (abs_nonneg _)) p.cost_nonneg

end Family
end Dulac.Summability
