module

public import Dulac.LocalReduction
public import Dulac.Dynamics.ElementaryPassage
public import Dulac.SaddleNode.Theorem

@[expose] public section

/-! # Reduction to first exits at rational hyperbolic saddles -/

namespace Dulac

theorem dulacFiniteness_of_rationalSaddles
    (hr : ∀ r : ℚ, 0 < r → Saddle.Powers (r:ℝ)) : DulacFiniteness :=
  dulacFiniteness_of_elementaryWords (Surface.elementaryWords hr @SaddleNode.nonempty_passage)

end Dulac
