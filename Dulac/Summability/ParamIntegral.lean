module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# Differentiation on a compact time interval

A local derivative bound follows from continuity on the product of
a closed disc with the integration interval.
-/

noncomputable section

open Filter Topology MeasureTheory Set Metric

namespace Dulac.Summability

theorem integral_derivative {V : Set ℂ} {a b : ℝ} {x : ℂ}
    {F D : ℂ → ℝ → ℂ} (hV : V ∈ 𝓝 x)
    (hF : ∀ y ∈ V, ContinuousOn (F y) (uIcc a b))
    (hD : ContinuousOn (Function.uncurry D) (V ×ˢ uIcc a b))
    (hd : ∀ y ∈ V, ∀ t ∈ uIcc a b, HasDerivAt (fun z => F z t) (D y t) y) :
    IntervalIntegrable (D x) volume a b ∧
      HasDerivAt (fun y => ∫ t in a..b, F y t) (∫ t in a..b, D x t) x := by
  obtain ⟨R, hp, hs⟩ := nhds_basis_closedBall.mem_iff.mp hV
  have hx := mem_of_mem_nhds hV
  have hi (y : ℂ) (hy : y ∈ V) : IntervalIntegrable (F y) volume a b := (hF y hy).intervalIntegrable
  have hj : IntervalIntegrable (D x) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    exact hD.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hx, ht⟩)
  let U := closedBall x R ×ˢ uIcc a b
  have hc : IsCompact U := (isCompact_closedBall _ _).prod isCompact_uIcc
  have hc' : ContinuousOn (fun z => ‖D z.1 z.2‖) U := hD.norm.mono (prod_mono hs Subset.rfl)
  obtain ⟨C, hC⟩ := hc.bddAbove_image hc'
  refine intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => C) (closedBall_mem_nhds _ hp) ?_ (hi x hx) (intervalIntegrable_iff.mp hj).1
    ?_ intervalIntegrable_const ?_
  · filter_upwards [hV] with y hy
    exact (intervalIntegrable_iff.mp (hi y hy)).1
  · exact Eventually.of_forall fun t ht y hy => hC ⟨(y, t), ⟨hy, uIoc_subset_uIcc ht⟩, rfl⟩
  · exact Eventually.of_forall fun t ht y hy => hd y (hs hy) t (uIoc_subset_uIcc ht)

end Dulac.Summability
