module

public import Dulac.SaddleNode.Passage

@[expose] public section

/-! # Lateral fiber normalization of the prepared saddle-node -/

open Filter Set Function Dulac.Saddle Dulac.Saddle.Axis
open scoped Topology ContDiff

noncomputable section
namespace Dulac.SaddleNode

variable {F : Point → Point} {l : ℝ}

open ReturnMap

/-- Values on the real rectangle of a lateral sectorial normalization.
The physical coordinate is the real part. -/
structure Fiber (k : ℕ) (P : Polynomial ℝ) (B : Point → ℝ) where
  r : ℝ
  s : ℝ
  rp : 0 < r
  sp : 0 < s
  V : Point → ℂ
  analytic : ∀ p ∈ region r s, AnalyticAt ℝ V p
  near : ∀ p ∈ region r s, ‖V p - (p.2 : ℂ)‖ < s / 8
  increasing : ∀ p ∈ region r s, 0 < (fderiv ℝ V p (0,1)).re
  equation : ∀ p ∈ region r s,
    fderiv ℝ V p (preparedField k P B p) = P.eval p.1 • V p
  limit : ∀ c ∈ Ioo 0 s, Tendsto (fun t => V (t,c)) right (𝓝 (c : ℂ))
  chamber : ∀ c ∈ Ioo 0 s, Algebra.InChamber (fun x : Algebra.Point 1 => V (x 0,c))

end Dulac.SaddleNode
