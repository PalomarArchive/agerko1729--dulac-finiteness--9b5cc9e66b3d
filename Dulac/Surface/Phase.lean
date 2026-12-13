module

public import Dulac.Surface.Branch
public import Dulac.Surface.Carry

@[expose] public section

/-! # A finite chain of oriented point blow-ups -/

namespace Dulac.Surface

open Set Filter
open scoped Topology

/-- Ambient dimension can change along the chain. -/
structure Phase where
  E : Type
  [group : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  [dim : FiniteDimensional ℝ E]
  energy : Energy E
  D : Set E
  compact : IsCompact (closure D)
  X : E → E
  smooth : ContDiff ℝ 1 X
  crossing : Crossing X D

attribute [instance] Phase.group Phase.space Phase.dim

namespace Phase

noncomputable section

variable (V : Phase)

def lift (p : V.E) (k : ℕ) (Y : V.E × V.E → V.E × V.E)
    (hY : ContDiff ℝ 1 Y)
    (he : EqOn Y (V.energy.transport p k V.X) (V.energy.lifted V.D p)) : Phase where
  E := V.E × V.E
  energy := V.energy.prod V.energy
  D := V.energy.lifted V.D p
  compact := V.energy.compact_lifted V.compact
  X := Y
  smooth := hY
  crossing := V.energy.crossing V.crossing he

inductive Chain : Phase → Phase → Prop
  | refl (V : Phase) : Chain V V
  | step (V : Phase) {W : Phase} (p : V.E) (hp : p ∈ vertices V.X V.D)
    (k : ℕ) (Y : V.E × V.E → V.E × V.E)
    (hY : ContDiff ℝ 1 Y) (he : EqOn Y (V.energy.transport p k V.X) (V.energy.lifted V.D p))
    (tail : Chain (V.lift p k Y hY he) W) : Chain V W

theorem Chain.trans {V W U : Phase} (h : Chain V W) (k : Chain W U) : Chain V U := by
  induction h with
  | refl _ => exact k
  | step V p hp a Y hY he _ ih => exact .step V p hp a Y hY he (ih k)

theorem Chain.infinite {V W : Phase} (h : Chain V W) (hi : (limitCyclesIn V.X V.D).Infinite) :
    (limitCyclesIn W.X W.D).Infinite := by
  induction h with
  | refl _ => exact hi
  | step V p hp a Y hY he _ ih => exact ih (V.energy.infinite_cycles he V.smooth hp.2 hi)

/-- The given depth suffices at every point of the closure. -/
def Bounded (n : ℕ) := ∀ x ∈ closure V.D, Depth V.X V.D x n

theorem Bounded.finite {V : Phase} {n : ℕ} (h : V.Bounded n) :
    (vertices V.X V.D).Finite := Depth.finite V.compact (fun x hx => ⟨n,h x hx⟩)

theorem Bounded.atlas {V : Phase} {n : ℕ} (h : V.Bounded n) : Atlas V.X V.D := by
  intro x hx
  obtain ⟨B,hB,_⟩ := h x hx
  exact ⟨B,hB⟩

theorem Bounded.terminal {V : Phase} (h : V.Bounded 0) (x : V.E) (hx : x ∈ closure V.D) :
    ∃ B : Patch V.D x, B.Models V.X ∧ B.SingleCrossing V.X ∧
      (V.X x = 0 → Resolution.Inv B.P B.Q 0) := by
  obtain ⟨B,hm,hb,_,hs⟩ := h x hx
  refine ⟨B,hm,B.singleCrossing hm hb V.crossing,fun hz => ?_⟩
  exact hs.resolve_left (not_not_intro ((B.zero_iff hm hx).mp hz))

end
end Phase
end Dulac.Surface
