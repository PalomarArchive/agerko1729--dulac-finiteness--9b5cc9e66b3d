module

public import Dulac.Saddle.Irrational
public import Dulac.ReturnMap.Alphabet

@[expose] public section

/-! # Irrational saddle letters in the return-map alphabet -/

noncomputable section

open Set Filter Topology Dulac.Algebra Dulac.Recovery Dulac.ReturnMap

namespace Dulac.Saddle

theorem Coordinates.irrational_letter {X : Axis.Point → Axis.Point} {o : Axis.Point}
    {ρ : ℝ} {U : Set Axis.Point} (C : Coordinates X o ρ U) (hρ : Irrational ρ) :
    ∃ (f : ℝ → ℝ) (g : PowerLog f), g.ρ = ρ ∧ ∀ᶠ s in ReturnMap.right, C.Passes s (f s) := by
  let r : Ratio := ⟨ρ,C.ratio_pos⟩
  obtain ⟨d,Q,_,hz,_,he⟩ := Coordinates.passage (ρ := r) C hρ
  have h := Ser.inChamber Q r.grid_fg
  have h₀ : h.expansion 0 = 0 := (Ser.radial_expansion Q h 0).trans hz
  let A (x : Algebra.Point 1) := 1 + Ser.radial Q x
  have hA : InChamber A := (InChamber.const 1).add h
  have hl : Tendsto A (orthant 1) (𝓝 1) := by
    simpa only [h₀,add_zero] using h.tendsto_constant.const_add 1
  let f (s : ℝ) := s^ρ * (A (fun _ ↦ s)).re
  have hp : ∀ᶠ s in ReturnMap.right, C.Passes s (f s) ∧ (A (fun _ ↦ s)).im = 0 := by
    filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-d.L))] with s hs
    have hx : d.L < -Real.log s := by
      have := (Real.log_lt_iff_lt_exp hs.1).mpr hs.2
      linarith
    have hv := he (-Real.log s) hx
    have hpow : Real.exp (-r.val * -Real.log s) = s^ρ := by
      rw [Real.rpow_def_of_pos hs.1]; congr 1; change -ρ * -Real.log s = _; ring
    rw [neg_neg,Real.exp_log hs.1,hpow,←Ser.value_eq (d.real_mem hx)] at hv
    exact ⟨hv.2,by simpa [A,Ser.radial] using hv.1⟩
  let g : PowerLog f := {
    ρ := ρ, δ := 1, k := 1, rpos := C.ratio_pos, dpos := zero_lt_one, kpos := zero_lt_one
    F := fun x _ ↦ A x
    coeff := InParam.lift hA, c := 1, pos := zero_lt_one, value := by simpa using hl
    eqn := by
      filter_upwards [hp] with t ht
      have hr : ((A (fun _ ↦ t)).re:ℂ) = A (fun _ ↦ t) :=
        Complex.ext rfl (by rw [Complex.ofReal_im,ht.2])
      simp only [Real.rpow_one,f,Complex.ofReal_mul,hr] }
  exact ⟨f,g,rfl,hp.mono fun _ h ↦ h.1⟩

end Dulac.Saddle
