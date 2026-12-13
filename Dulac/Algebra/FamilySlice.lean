module

public import Dulac.Algebra.Family
public import Dulac.Recovery.Presentation

@[expose] public section

/-!
# Scalar presentation of the weighted slice

The other logarithmic coordinates are centred and real. No assumption
that they lie in the shrinking cores is made.
-/

noncomputable section

open scoped NNReal

namespace Dulac.Algebra.Family

open Recovery

variable {n : ℕ} {A : Region (n + 1)} {G : Grids (n + 1)} {r : ℝ} (p : Family A G r)

def weights : Weights := A.scalarWeights (Fin.last n) p.wide r p.grows

theorem weights_core (l : ℕ) : p.weights.core l = A.deepCore l (Fin.last n) :=
  A.scalar_core _ _ _ _ _

theorem weights_subset (l : ℕ) : (p.weights.core l).domain ⊆ ((A.deep l).core (Fin.last n)).domain := by
  rw [p.weights_core]; rfl

/-- Restriction of the summand on the scalar core of (4.25). -/
def restriction (x : Point n) (l : ℕ) : Ser (G (Fin.last n)) (p.weights.core l) ℂ :=
  Ser.transport (ContinuousLinearMap.id ℂ ℂ) Set.Subset.rfl (p.weights_subset l)
    ((p.term l).slice (A.extraction_domain l) (ofR x))

theorem point_restriction {x : Point n} (hx : x ∈ A.init.ray) (l : ℕ) (t : (p.weights.core l).domain) :
    Ser.point _ _ _ t (p.restriction x l) = (p.term l).f (Fin.snoc (ofR x) t.val) := by
  rw [restriction, Ser.point_transport, ContinuousLinearMap.id_apply]
  exact (p.term l).point_slice _ (A.init.common_subset_summand l (A.init.real_mem hx)) _

theorem coeff_restriction (x : Point n) (l : ℕ) (a : ℝ) :
    Ser.coeff _ _ _ a (p.restriction x l) = p.part a l (ofR x) := by
  rw [restriction, Ser.coeff_transport, ContinuousLinearMap.id_apply]
  rfl

/-- The centred real fibre inherits a scalar presentation at the same rate. -/
def slice {x : Point n} (hx : x ∈ A.init.ray) : Presentation (G (Fin.last n)) p.weights ℂ where
  f l t := (p.term l).f (Fin.snoc (ofR x) t)
  bound l := (p.term l).bound
  norm_le l _ ht := (p.term l).norm_le _ (A.scalar_fibre hx p.wide _ p.grows ht)
  holo l _ ht :=
    ((p.term l).analytic_slice (A.scalar_fibre hx p.wide _ p.grows ht)).differentiableAt.differentiableWithinAt
  restriction := p.restriction x
  onCore l t := (p.point_restriction hx l t).symm
  summable := p.summable

theorem slice_value {x : Point n} (hx : x ∈ A.init.ray) (t : ℂ) :
    (p.slice hx).value t = p.value (Fin.snoc (ofR x) t) := rfl

theorem slice_coeff {x : Point n} (hx : x ∈ A.init.ray) (a : ℝ) :
    (p.slice hx).coeff a = p.coeff a (ofR x) :=
  tsum_congr fun l => p.coeff_restriction x l a

end Dulac.Algebra.Family
