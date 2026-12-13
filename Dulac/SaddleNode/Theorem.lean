module

public import Dulac.Node.Normalization
public import Dulac.SaddleNode.Paired

@[expose] public section

/-! # Both passage directions at any prepared analytic saddle-node -/

namespace Dulac.SaddleNode

theorem nonempty_passage {k : ℕ} {P : Polynomial ℝ} {B : (ℝ × ℝ) → ℝ}
    (hk : 0 < k) (hP : P.natDegree ≤ k) (h₀ : P.eval 0 < 0) (hB : AnalyticAt ℝ B 0) :
    Nonempty (Passage k P B) :=
  Fiber.passage hk hP h₀ hB (Node.exists_fiber hk h₀.ne hB).some

end Dulac.SaddleNode
