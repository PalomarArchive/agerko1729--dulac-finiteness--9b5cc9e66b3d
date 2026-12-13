module

public import Dulac.ReturnMap.Word
public import Dulac.Algebra.ParamEval

@[expose] public section

/-!
# Analytic data of the letters in Definition 6.1

These predicates describe functions, without assuming endpoint
nonoscillation, quasi-analyticity of words, or a dynamical realization.
All identities are identities of one-sided germs. The lateral factors
in a paired passage can be complex.
-/

namespace Dulac.ReturnMap

open Dulac.Algebra Filter
open scoped Topology

noncomputable section

abbrev Map := ℝ → ℝ

/-- An analytic change of marking as a positive germ. -/
def Regular (f : Map) := ∃ h : Map,
  AnalyticAt ℝ h 0 ∧ h 0 = 0 ∧ 0 < deriv h 0 ∧ f =ᶠ[right] h

/-- The power and logarithmic-parameter form, with the pure-power
case included by taking a constant family in the last argument. -/
structure PowerLog (f : Map) where
  ρ : ℝ
  δ : ℝ
  k : ℝ
  rpos : 0 < ρ
  dpos : 0 < δ
  kpos : 0 < k
  F : Point 1 → ℂ → ℂ
  coeff : InParam F
  c : ℝ
  pos : 0 < c
  value : Tendsto (fun x => F x 0) (orthant 1) (𝓝 (c : ℂ))
  eqn : ∀ᶠ t in right, (f t : ℂ) =
    (t^ρ : ℝ) * F (fun _ => t^δ) ((t^k * Real.log t : ℝ) : ℂ)

/-- Positive leading Laurent term, an arbitrary finite regular
part in the reciprocal variable, and a real logarithmic residue. -/
structure Action where
  k : ℕ
  rank : 0 < k
  a : ℝ
  lead : 0 < a
  low : Fin k → ℝ
  μ : ℝ

def Action.run (A : Action) (s : ℝ) :=
  A.a / s^A.k + (∑ i, A.low i / s^i.val) - A.μ * Real.log s

/-- Equation (2.29) with the target written as z H(z). -/
structure Paired (f : Map) where
  A : Action
  C : Point 1 → ℂ
  hc : InChamber C
  c : ℝ
  cp : 0 < c
  cval : Tendsto C (orthant 1) (𝓝 (c : ℂ))
  H : ℂ → ℂ
  ha : AnalyticAt ℂ H 0
  d : ℝ
  dp : 0 < d
  dval : H 0 = (d : ℂ)
  eqn : ∀ᶠ s in right, (f s : ℂ) =
    let z := (Real.exp (-A.run s) : ℂ) * C (fun _ => s)
    z * H z

/-- The analytic alphabet. Increasingness and endpoint behaviour are
tracked by Letter. Analytic pre- and post-compositions can also be
recorded as separate regular letters. -/
inductive Admissible : Letter → Prop
  | regular (l : Letter) (h : Word.height [l] = 0) (r : Regular l.map) : Admissible l
  | power (l : Letter) (h : Word.height [l] = 0) (r : PowerLog l.map) : Admissible l
  | contracting (l : Letter) (h : Word.height [l] = 1) (p : Paired l.map) : Admissible l
  | expanding (l : Letter) (h : Word.height [l] = -1) (f : Map) (p : Paired f)
      (inv : ∀ᶠ s in right, f (l.map s) = s) : Admissible l

end
end Dulac.ReturnMap
