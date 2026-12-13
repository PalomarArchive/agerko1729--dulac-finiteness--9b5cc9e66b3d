module

public import Dulac.Saddle.ResonantGraph
public import Dulac.Algebra.Inverse

@[expose] public section

/-! # Exact power–log representation from the resonant first integral -/

open Filter Set Function Dulac.Algebra Dulac.ReturnMap
open scoped Topology NNReal

noncomputable section
namespace Dulac.Saddle.Resonance

theorem Action.powerLog {P : Problem} (B : Action P) {f : ℝ → ℝ}
    (hf : Tendsto (fun s => f s / s^P.ρ.val) right (𝓝 1))
    {Vin Vout : X → ℂ} (hin : InChamber Vin) (hout : InChamber Vout)
    (he : ∀ᶠ s in right, (Real.log s + B.singular (s^P.ρ.p) : ℝ) + Vin (fun _ => s) =
      (B.singular ((f s)^P.ρ.q) : ℂ) + Vout (fun _ => f s)) :
    Nonempty (PowerLog f) := by
  obtain ⟨Q,a,hQ,ha,h₀,h₁,h⟩ := B.on_graph hf hin hout he
  obtain ⟨G,hG,ht,hi⟩ := hQ.inverse h₀ h₁ ha
  exact Action.of_inverse hf hG ht hi h

end Dulac.Saddle.Resonance
