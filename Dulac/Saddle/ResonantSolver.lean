module

public import Dulac.Saddle.ResonantChannels
public import Dulac.Saddle.RadialPrimitive
public import Dulac.Summability.Multipliers
public import Dulac.Summability.Resolvent

@[expose] public section

/-!
# Solving the individual equations for a logarithmic first integral

Nonresonant terms have an explicit factor `w^(k+1)`. After division
by this factor the zero eigenvalue gives an ordinary primitive.
For the other channels the reciprocal coordinate gives the bounded
directional resolvent.
-/

noncomputable section

open Filter Topology Set Dulac.Summability

namespace Dulac.Saddle.Resonance

abbrev Pair := ℕ × ℕ

structure Problem where
  ρ : Finite.Rational
  k : ℕ
  rank : 0 < k
  c : ℝ
  leading : c ≠ 0
  source : Pair → ℝ
  coupling : Pair → ℝ
  hsource : Summable (fun i ↦ |source i|)
  hcoupling : Summable (fun i ↦ |coupling i|)

namespace Problem
variable (P : Problem)

abbrev gap := Channel.gap P.ρ P.c
abbrev loss := Channel.loss P.ρ P.k P.c

lemma gap_pos : 0 < P.gap := Channel.gap_pos _ P.leading
lemma loss_pos : 0 < P.loss := Channel.loss_pos _ _ P.leading

def size := ∑' i, |P.coupling i|

lemma size_nonneg : 0 ≤ P.size := tsum_nonneg fun _ ↦ abs_nonneg _

end Problem

/-- The boundary can be increased without changing the damping rate. -/
structure Solver (P : Problem) where
  A : Domain
  order : A.k = P.k
  r : ℝ
  grows : 1 < r
  decays : r < Real.exp (A.damping P.gap)
  R : ℝ
  pos : 0 < R
  unit : R ≤ 1
  disk : 2 ≤ A.L*R^A.k
  small : R * A.price r P.gap * (P.loss + P.size) ≤ 1/2

theorem Problem.exists_solver (P : Problem) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ∃ S : Solver P, S.A.a = a := by
  let B : Domain := ⟨P.k,P.rank,a,ha,ha',2,le_rfl⟩
  obtain ⟨r,hr,hr'⟩ := exists_between (Real.one_lt_exp_iff.mpr (B.damping_pos P.gap_pos))
  have he : ∀ᶠ R in 𝓝 (0:ℝ), R * B.price r P.gap * (P.loss + P.size) < 1/2 :=
    ((continuousAt_id.mul continuousAt_const).mul continuousAt_const).eventually_lt
      continuousAt_const (by norm_num)
  obtain ⟨R,hR,hsmall⟩ := ((show ∀ᶠ R in 𝓝[>] (0:ℝ), R ∈ Ioo 0 1 from
    Ioo_mem_nhdsGT zero_lt_one).and (nhdsWithin_le_nhds he)).exists
  let A : Domain := { B with L := max 2 (2/R^P.k), large := le_max_left _ _ }
  have hd : 2 ≤ A.L*R^A.k := (div_le_iff₀ (pow_pos hR.1 _)).mp (le_max_right _ _)
  exact ⟨⟨A,rfl,r,hr,hr',R,hR.1,hR.2.le,hd,hsmall.le⟩,rfl⟩

namespace Solver

variable {P : Problem} (S : Solver P)

abbrev price := S.A.price S.r P.gap

lemma price_pos : 0 < S.price := S.A.price_pos S.grows S.decays

def multiplier (b : ℝ) (n : ℕ) : Piece (S.A.dom 0) where
  f z := b*z^n
  diff := (differentiableOn_const _).mul (differentiableOn_id.pow n)
  bound := |b| * S.R^n
  norm_le z hz := by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (S.A.radius_le hz S.pos.le S.disk) n) (abs_nonneg _)

abbrev Series := Family S.A S.r

def baseTerm (b : ℝ) (n : ℕ) : S.Series := Family.single S.grows 0 (S.multiplier b n)

lemma cost_baseTerm (b : ℝ) (n : ℕ) : (S.baseTerm b n).cost = |b| * S.R^n := by
  rw [baseTerm,Family.cost_single,pow_zero,one_mul]
  rfl

lemma value_baseTerm (b : ℝ) (n : ℕ) (z : ℂ) : (S.baseTerm b n).value z = b*z^n := by
  rw [baseTerm,Family.value_single]
  rfl

def times (p : S.Series) (b : ℝ) (n : ℕ) : S.Series := p.multiply (S.multiplier b n)

lemma value_times (p : S.Series) (b : ℝ) (n : ℕ) (z : ℂ) :
    (S.times p b n).value z = b*z^n*p.value z := p.value_multiply _ _

lemma cost_times (p : S.Series) (b : ℝ) (n : ℕ) :
    (S.times p b n).cost = |b| * S.R^n*p.cost := p.cost_multiply _

lemma cost_times_le (p : S.Series) (b : ℝ) {n : ℕ} (hn : 0 < n) :
    (S.times p b n).cost ≤ |b| * S.R*p.cost := by
  rw [cost_times]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by simpa using pow_le_pow_of_le_one S.pos.le S.unit (show 1 ≤ n from hn))
    (abs_nonneg _)) p.cost_nonneg

structure State where
  i : Channel P.ρ
  p : S.Series

namespace State

variable {S} (t : S.State)

abbrev cost := t.p.cost
abbrev rate := t.i.rate P.c

def solve : S.Series := by
  classical
  exact if h : t.i = 0 then S.baseTerm 0 0
    else (t.p.exists_solve P.gap_pos S.decays (Channel.rate_gap h P.leading)).choose

lemma solve_zero (h : t.i = 0) : t.solve = S.baseTerm 0 0 := by simp [solve,h]

lemma solve_spec (h : t.i ≠ 0) :
    t.solve.cost ≤ S.price / |t.rate| * t.cost ∧
      ∀ z ∈ S.A.common, S.A.op t.rate t.solve.value z = t.p.value z := by
  rw [solve,dite_eq_right h]
  exact (t.p.exists_solve P.gap_pos S.decays (Channel.rate_gap h P.leading)).choose_spec

lemma rate_cost : |t.rate| * t.solve.cost ≤ S.price*t.cost := by
  by_cases h : t.i = 0
  · rw [t.solve_zero h,S.cost_baseTerm,abs_zero,zero_mul,mul_zero]
    exact mul_nonneg S.price_pos.le t.p.cost_nonneg
  have hp : 0 < |t.rate| := P.gap_pos.trans_le (Channel.rate_gap h P.leading)
  rw [mul_comm]
  apply (le_div_iff₀ hp).mp
  rw [←div_mul_eq_mul_div]
  exact (t.solve_spec h).1

lemma damping_cost : t.i.damping P.k * t.solve.cost ≤ P.loss * (S.price*t.cost) := by
  by_cases h : t.i = 0
  · rw [t.solve_zero h,S.cost_baseTerm,abs_zero,zero_mul,mul_zero]
    exact mul_nonneg P.loss_pos.le (mul_nonneg S.price_pos.le t.p.cost_nonneg)
  calc
    _ ≤ (P.loss * |t.rate|) * t.solve.cost :=
      mul_le_mul_of_nonneg_right (Channel.damping_le h P.leading _) t.solve.cost_nonneg
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left t.rate_cost P.loss_pos.le

lemma solve_cost : t.solve.cost ≤ S.price/P.gap*t.cost := by
  by_cases h : t.i = 0
  · rw [t.solve_zero h,S.cost_baseTerm,abs_zero,zero_mul]
    exact mul_nonneg (div_nonneg S.price_pos.le P.gap_pos.le) t.p.cost_nonneg
  exact (t.solve_spec h).1.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left S.price_pos.le P.gap_pos (Channel.rate_gap h P.leading)) t.p.cost_nonneg)

/-- The coefficient in the first integral, including the common
factor suppressed in the nonresonant equations. -/
def correction : S.Series := by
  classical
  exact if t.i = 0 then t.p.primitive S.pos.le S.disk else S.times t.solve 1 (P.k+1)

lemma correction_cost : t.correction.cost ≤ (1+S.price/P.gap)*t.cost := by
  have hh : 0 ≤ S.price / P.gap := (div_pos S.price_pos P.gap_pos).le
  unfold correction
  split
  · rw [Family.cost_primitive]
    exact mul_le_mul_of_nonneg_right (S.unit.trans (le_add_of_nonneg_right hh)) t.p.cost_nonneg
  · refine (S.cost_times_le _ _ (by omega)).trans ?_
    rw [abs_one,one_mul]
    exact (mul_le_of_le_one_left t.solve.cost_nonneg S.unit).trans (t.solve_cost.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) t.p.cost_nonneg))

lemma correction_zero : t.correction.value 0 = 0 := by
  unfold correction
  split
  · exact Family.primitive_zero _ _ _
  · simp [value_times]

end State
end Solver
end Dulac.Saddle.Resonance
