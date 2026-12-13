module

public import Dulac.Algebra.Powers

@[expose] public section

/-!
# Absolutely convergent sums of weighted presentations

The costs serve as summable majorants. The two summation indices can
be exchanged both on the common domain and in the cost. Product-core
restrictions converge in the Banach space of series.
-/

noncomputable section

open Filter Topology
open scoped NNReal

namespace Dulac.Algebra.Family

variable {n : ℕ} {G : Grids n} {A : Region n} {r : ℝ}

theorem cost_nonneg (p : Family A G r) : 0 ≤ p.cost :=
  tsum_nonneg fun l => (p.bound_nonneg l).trans (p.bound_le l)

theorem restriction_le (p : Family A G r) (l : ℕ) :
    ‖(p.term l).restriction‖ ≤ (p.term l).bound := by
  refine (BoundedContinuousFunction.norm_le (p.bound_nonneg l)).mpr fun T => ?_
  change ‖ProductSer.point (A.deep l) G T (p.term l).restriction‖ ≤ _
  rw [← (p.term l).onCore]
  exact (p.term l).norm_le _ (A.productCore_subset_summand l T.property)

variable {ι : Type*} (p : ι → Family A G r) (hp : Summable (fun i => (p i).cost))

include hp in
theorem summable_weighted :
    Summable (Function.uncurry (fun i l => r ^ l * ((p i).term l).bound)) :=
  (summable_prod_of_nonneg (fun a => ((p a.1).bound_nonneg a.2).trans ((p a.1).bound_le a.2))).mpr
    ⟨fun i => (p i).summable, hp⟩

include hp in
theorem summable_double_bound : Summable (Function.uncurry (fun i l => ((p i).term l).bound)) :=
  Summable.of_nonneg_of_le (fun a => (p a.1).bound_nonneg a.2) (fun a => (p a.1).bound_le a.2)
    (summable_weighted p hp)

include hp in
theorem summable_bounds (l : ℕ) : Summable (fun i => ((p i).term l).bound) :=
  (summable_double_bound p hp).prod_symm.prod_factor l

include hp in
theorem summable_restriction (l : ℕ) : Summable (fun i => ((p i).term l).restriction) :=
  (summable_bounds p hp l).of_norm_bounded fun i => (p i).restriction_le l

def sumTerm (l : ℕ) : Piece (A.summand l) (A.deep l) G where
  f T := ∑' i, ((p i).term l).f T
  analytic := by
    intro γ t hγ ht
    obtain ⟨V, hsub, hopen, hV⟩ := _root_.mem_nhds_iff.mp
      (hγ.eventually_analyticAt.and (hγ.continuousAt.eventually ((A.isOpen_summand l).mem_nhds ht)))
    have hd : DifferentiableOn ℂ (fun z => ∑' i, ((p i).term l).f (γ z)) V :=
      Complex.differentiableOn_tsum_of_summable_norm (summable_bounds p hp l)
        (fun i z hz => (((p i).term l).analytic (hsub hz).1 (hsub hz).2).differentiableAt.differentiableWithinAt)
        hopen (fun i z hz => ((p i).term l).norm_le (γ z) (hsub hz).2)
    exact hd.analyticOnNhd hopen _ hV
  bound := ∑' i, ((p i).term l).bound
  norm_le := by
    intro T hT
    have h i := ((p i).term l).norm_le _ hT
    have hs := Summable.of_nonneg_of_le (fun i => norm_nonneg _) h (summable_bounds p hp l)
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum h (summable_bounds p hp l))
  restriction := ∑' i, ((p i).term l).restriction
  onCore := by
    intro T
    rw [(ProductSer.point _ _ T).map_tsum (summable_restriction p hp l)]
    exact tsum_congr fun i => ((p i).term l).onCore T

variable (hw : Real.pi / 2 < A.θ) (hr : 1 < r)

def seriesSum : Family A G r where
  wide := hw
  grows := hr
  term := sumTerm p hp
  summable := by
    have h := (summable_weighted p hp).prod_symm.prod
    exact h.congr fun l => tsum_mul_left (a := r ^ l) (f := fun i => ((p i).term l).bound)

theorem cost_seriesSum : (seriesSum p hp hw hr).cost = ∑' i, (p i).cost := by
  rw [cost]
  exact (tsum_congr fun l => tsum_mul_left.symm).trans (summable_weighted p hp).tsum_comm

theorem value_seriesSum {T : CPoint n} (hT : T ∈ A.common) :
    (seriesSum p hp hw hr).value T = ∑' i, (p i).value T := by
  have h : Summable (Function.uncurry (fun i l => ((p i).term l).f T)) :=
    (summable_double_bound p hp).of_norm_bounded fun a =>
      ((p a.1).term a.2).norm_le T (A.common_subset_summand a.2 hT)
  exact h.tsum_comm

end Dulac.Algebra.Family
