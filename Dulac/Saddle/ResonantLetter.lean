module

public import Dulac.Saddle.ResonantArc
public import Dulac.Saddle.RelativeExit
public import Dulac.Saddle.ResonantExtraction

@[expose] public section

/-! # The power–log letter of a prepared resonant saddle -/

noncomputable section

open Filter Topology Set Dulac.ReturnMap

namespace Dulac.Saddle.Resonance

theorem Action.letter {P : Problem} (B : Action P) {X : Axis.Point → Axis.Point}
    {o : Axis.Point} {U : Set Axis.Point} {ρ : ℝ} (C : Coordinates X o ρ U)
    (hρ : ρ = P.ρ.val) (h : ∀ z, ‖z‖ ≤ 1 → C.data.model ρ z = P.velocity (B.b z) z) :
    ∃ f, Nonempty (PowerLog f) ∧ ∀ᶠ s in right, C.Passes s (f s) := by
  subst ρ
  let ρ : Ratio := ⟨P.ρ.val,P.ρ.pos⟩
  obtain ⟨f,hf,hp⟩ := C.data.relative_exit ρ
  have ht : Tendsto f right (𝓝 0) := by
    have hb := hf.mul ((rpow_right P.ρ.pos).mono_right nhdsWithin_le_nhds)
    rw [mul_zero] at hb
    refine hb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hs _).ne'
  obtain ⟨S,_⟩ := P.exists_solver (a := 1/2) (by norm_num) (by norm_num)
  exact ⟨f,B.powerLog hf (S.inChamber true) (S.inChamber false) (B.gate_identity S C h ht hp),
    hp.mono (fun _ hs ↦ Coordinates.passes_of_prepared (ρ := ρ) C hs)⟩

end Dulac.Saddle.Resonance
