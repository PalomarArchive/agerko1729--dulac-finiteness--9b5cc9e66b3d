module

public import Dulac.RationalReduction
public import Dulac.Saddle.Powers

@[expose] public section

/-!
# Dulac's finiteness theorem

The theorem applies to each fixed real polynomial planar vector field.
It includes singularities at infinity, common factors of the components,
and all degrees. The counted objects are isolated periodic orbit images.
-/

namespace Dulac

/-- Local transition words in every required saddle and saddle-node chart. -/
theorem Surface.elementary_local_words : Surface.ElementaryWords :=
  Surface.elementaryWords (fun r _ => Saddle.powers (r : ℝ)) @SaddleNode.nonempty_passage

/-- Theorem 1.1. Every real polynomial vector field in the plane has
finitely many limit cycles. -/
theorem dulac_finiteness : DulacFiniteness :=
  dulacFiniteness_of_elementaryWords Surface.elementary_local_words

/-- The finiteness theorem applied to a pair of real bivariate polynomials. -/
theorem finite_limitCycles (P Q : MvPolynomial (Fin 2) ℝ) :
    (limitCycles (field P Q)).Finite :=
  dulac_finiteness P Q

end Dulac
