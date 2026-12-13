module

public import Dulac.ReturnMap.PairLetter
public import Dulac.SaddleNode.Strong

@[expose] public section

/-! # First integrals and marked transitions in a saddle sector -/

open Filter Set Function Dulac.Saddle Dulac.Saddle.Axis
open scoped Topology ContDiff

noncomputable section
namespace Dulac.SaddleNode

variable {F : Point → Point} {l : ℝ}

open ReturnMap

def preparedField (k : ℕ) (P : Polynomial ℝ) (B : Point → ℝ) (p : Point) : Point :=
  (p.1^(k+1), P.eval p.1 * p.2 + p.1^(k+1) * B p)

def region (r s : ℝ) : Set Point := Ioo 0 r ×ˢ Ioo (-s) s

/-- The incoming section is horizontal, the outgoing section vertical.
The integral also locates the origin of the outgoing marking. -/
structure Passage (k : ℕ) (P : Polynomial ℝ) (B : Point → ℝ) where
  r : ℝ
  s : ℝ
  rp : 0 < r
  sp : 0 < s
  I : Point → ℝ
  diff : ∀ p ∈ region r s, DifferentiableAt ℝ I p
  invariant : ∀ p ∈ region r s, fderiv ℝ I p (preparedField k P B p) = 0
  zero : Tendsto I (𝓝[region r s] 0) (𝓝 0)
  marking : ∀ c ∈ Ioo 0 s, ∀ d ∈ Ioo 0 r, ∀ y₀ ∈ Ioo (-s) s, I (d,y₀) = 0 →
    ∃ l m : Letter, Admissible l ∧ Admissible m ∧
      (∀ᶠ t in right, m.map (l.map t) = t) ∧
      ∀ᶠ t in right, ∀ y ∈ Ioo (-s) s, I (t,c) = I (d,y) → y = y₀ + l.map t

end Dulac.SaddleNode
