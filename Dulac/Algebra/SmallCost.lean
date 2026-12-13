module

public import Dulac.Algebra.UniformTrace
public import Dulac.Algebra.SeriesSum
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

/-!
# Smallness after restriction (Lemma 4.12)

Remove the trace of each summand separately. For fixed index the
restricted domains eventually lie in the earlier product core.
Uniform convergence there and summability of the original costs
give convergence of the new costs to zero.
-/

noncomputable section

open Filter Topology
open scoped NNReal

namespace Dulac.Algebra

variable {n : ℕ}

namespace Region

variable (A : Region n)

/-- Increase only the lower bounds of the cores. -/
def shrink (k : ℝ) : Region n where
  core i := ⟨max (A.core i).L k, (A.core i).κ, (A.core i).pos,
    (A.core i).lt.trans_le (le_max_left _ _)⟩
  weights := A.weights
  θ := A.θ
  angle_pos := A.angle_pos

theorem shrink_refines (k : ℝ) : (A.shrink k).Refines A :=
  ⟨fun _ => le_max_left _ _, fun _ => le_rfl, Finset.Subset.rfl, le_rfl⟩

theorem shrink_subset_deep (l : ℕ) : ∀ᶠ k in atTop, (A.shrink k).base ⊆ (A.deep l).base := by
  have he : ∀ᶠ k in atTop, ∀ i, (A.deepCore l i).L ≤ k :=
    eventually_all.mpr fun i => eventually_ge_atTop _
  filter_upwards [he] with k hk T hT i
  exact (A.deepCore l i).nested (d' := (A.shrink k).core i)
    ((hk i).trans (le_max_right _ _)) le_rfl (hT i)

theorem summand_nonempty (l : ℕ) : (A.summand l).Nonempty :=
  ⟨ofR (fun i => (A.core i).L + 1), A.common_subset_summand l (A.real_mem fun _ => lt_add_one _)⟩

end Region

@[simp] theorem phases_const (d : Point n) : phases d 0 = 1 := by
  simp [phases, phase, Recovery.power]

theorem ChamberData.Matches.shrink {A : Region n} {D : ChamberData n}
    (h : D.Matches A) (k : ℝ) : D.Matches (A.shrink k) := h

def zeroIndex {G : Grids n} (hg : ∀ i, Generated (G i)) : Index G :=
  ⟨0, fun i => (hg i).zero_mem⟩

namespace Family

variable {A : Region n} {G : Grids n} {r : ℝ} (p : Family A G r)

theorem full_const (d : Point n) : p.full d 0 = p.full 0 0 := by
  rw [full_phase, phases_const, one_mul]

theorem norm_trace_le (l : ℕ) : ‖p.fullPart 0 0 l‖ ≤ (p.term l).bound :=
  (ProductSer.norm_constant_le _).trans (p.restriction_le l)

def traceError (l : ℕ) (T : CPoint n) : ℂ := (p.term l).f T - p.fullPart 0 0 l

def traceSet (k : ℝ) (l : ℕ) := (fun T => ‖p.traceError l T‖) '' (A.shrink k).summand l

def traceBound (k : ℝ) (l : ℕ) := sSup (p.traceSet k l)

theorem traceSet_nonempty (k : ℝ) (l : ℕ) : (p.traceSet k l).Nonempty :=
  ((A.shrink k).summand_nonempty l).image _

theorem traceSet_le (k : ℝ) (l : ℕ) : 2 * (p.term l).bound ∈ upperBounds (p.traceSet k l) := by
  rintro _ ⟨T, hT, rfl⟩
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    ((p.term l).norm_le _ ((A.shrink_refines k).summand_subset l hT)) (p.norm_trace_le l))

theorem traceError_le (k : ℝ) (l : ℕ) (T : CPoint n) (hT : T ∈ (A.shrink k).summand l) :
    ‖p.traceError l T‖ ≤ p.traceBound k l :=
  le_csSup ⟨_, p.traceSet_le k l⟩ ⟨T, hT, rfl⟩

theorem traceBound_le (k : ℝ) (l : ℕ) : p.traceBound k l ≤ 2 * (p.term l).bound :=
  csSup_le (p.traceSet_nonempty k l) (p.traceSet_le k l)

theorem traceBound_nonneg (k : ℝ) (l : ℕ) : 0 ≤ p.traceBound k l := by
  obtain ⟨T, hT⟩ := (A.shrink k).summand_nonempty l
  exact (norm_nonneg _).trans (p.traceError_le k l T hT)

theorem traceBound_tendsto (l : ℕ) : Tendsto (fun k => p.traceBound k l) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ := ProductSer.uniform_trace (p.term l).restriction _ (half_pos hε)
  filter_upwards [eventually_ge_atTop M, A.shrink_subset_deep l] with k hk hsub
  rw [dist_zero_right, Real.norm_of_nonneg (p.traceBound_nonneg k l)]
  refine lt_of_le_of_lt (csSup_le (p.traceSet_nonempty k l) ?_) (half_lt_self hε)
  rintro _ ⟨T, hT, rfl⟩
  let S : (A.deep l).base := ⟨T, hsub hT.1⟩
  have hle : ∀ i, M ≤ (T i).re := fun i => hk.trans ((le_max_right _ _).trans (hT.1 i).1.le)
  have he := hM S hle
  rw [dist_eq_norm, ← (p.term l).onCore] at he
  exact he.le

variable (hg : ∀ i, Generated (G i))

def traceTerm (k : ℝ) (l : ℕ) : Piece ((A.shrink k).summand l) ((A.shrink k).deep l) G where
  f := p.traceError l
  analytic := fun hγ ht =>
    ((p.term l).analytic hγ ((A.shrink_refines k).summand_subset l ht)).sub analyticAt_const
  bound := p.traceBound k l
  norm_le := p.traceError_le k l
  restriction := ((p.restrict (A.shrink_refines k) p.wide (fun _ => Set.Subset.rfl)
    p.grows le_rfl).term l).restriction -
    ProductSer.term ((A.shrink k).deep l) (zeroIndex hg) (p.fullPart 0 0 l)
  onCore := by
    intro T
    rw [map_sub, ← Piece.onCore, ProductSer.point_term]
    simp only [zeroIndex, liftPower_zero, mul_one]
    rfl

theorem weightedTrace_le (k : ℝ) (l : ℕ) :
    ‖r ^ l * p.traceBound k l‖ ≤ 2 * (r ^ l * (p.term l).bound) := by
  have hr := pow_nonneg (zero_lt_one.trans p.grows).le l
  rw [Real.norm_of_nonneg (mul_nonneg hr (p.traceBound_nonneg k l)), mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (p.traceBound_le k l) hr

def traceFamily (k : ℝ) : Family (A.shrink k) G r where
  wide := p.wide
  grows := p.grows
  term := p.traceTerm hg k
  summable := (p.summable.mul_left 2).of_norm_bounded (p.weightedTrace_le k)

theorem value_traceFamily (k : ℝ) {T : CPoint n} (hT : T ∈ A.common) :
    (p.traceFamily hg k).value T = p.value T - p.full 0 0 :=
  (p.summable_norm hT).of_norm.tsum_sub (p.summable_fullPart 0 0).of_norm

theorem cost_traceFamily_le (k : ℝ) : (p.traceFamily hg k).cost ≤ 2 * p.cost := by
  rw [cost, cost, ← tsum_mul_left]
  exact (p.traceFamily hg k).summable.tsum_le_tsum
    (fun l => (le_abs_self _).trans (p.weightedTrace_le k l)) (p.summable.mul_left 2)

theorem cost_traceFamily_tendsto : Tendsto (fun k => (p.traceFamily hg k).cost) atTop (𝓝 0) := by
  have ht : ∀ l, Tendsto (fun k => r ^ l * p.traceBound k l) atTop (𝓝 0) := fun l => by
    simpa using (p.traceBound_tendsto l).const_mul (r ^ l)
  have h := tendsto_tsum_of_dominated_convergence (p.summable.mul_left 2) ht
    (Eventually.of_forall p.weightedTrace_le)
  rw [tsum_zero] at h
  exact h

end Family
end Dulac.Algebra
