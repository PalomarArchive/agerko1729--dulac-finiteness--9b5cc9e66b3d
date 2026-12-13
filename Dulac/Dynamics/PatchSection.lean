module

public import Dulac.Surface.Patch
public import Dulac.Dynamics.Collar
public import Dulac.Dynamics.Transverse

@[expose] public section

/-!
# Single crossings in a surface patch
-/

namespace Dulac.Surface

open Set Filter Function
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Set E} {x : E}

/-- Small straight transverse sections meet a given physical
periodic orbit at most once, uniformly in the orbit. -/
def Patch.SingleCrossing (B : Patch D x) (X : E → E) : Prop :=
  ∀ v : Plane, det v (B.model 0) ≠ 0 → ∃ δ > (0 : ℝ),
    ∀ K, IsPeriodicOrbit X K → K ⊆ D → {t ∈ Ioo (-δ) δ | B.lift (t • v) ∈ K}.Subsingleton

end Dulac.Surface
