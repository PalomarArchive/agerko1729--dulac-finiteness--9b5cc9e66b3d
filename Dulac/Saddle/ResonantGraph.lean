module

public import Dulac.Saddle.ResonantParameter

@[expose] public section

/-! # The logarithmic parameter on the physical first-exit graph -/

open Filter Set Function Dulac.Algebra Dulac.ReturnMap
open scoped Topology NNReal

noncomputable section
namespace Dulac.Saddle.Resonance

namespace Action

variable {P : Problem} (B : Action P) {f : ℝ → ℝ} {Vin Vout : X → ℂ}

theorem on_graph (hf : Tendsto (fun s => f s / s^P.ρ.val) right (𝓝 1))
    (hin : InChamber Vin) (hout : InChamber Vout)
    (he : ∀ᶠ s in right, (Real.log s + B.singular (s^P.ρ.p) : ℝ) + Vin (fun _ => s) =
      (B.singular ((f s)^P.ρ.q) : ℂ) + Vout (fun _ => f s)) :
    ∃ (Q : X → ℂ → ℂ) (a : ℂ), InParam Q ∧ a ≠ 0 ∧
      Tendsto (fun x => Q x 0) (orthant 1) (𝓝 0) ∧
      Tendsto (fun x => deriv (Q x) 0) (orthant 1) (𝓝 a) ∧
      ∀ᶠ s in right, Q (fun _ => s) ((f s / s^P.ρ.val - 1 : ℝ) : ℂ) =
        (s^(P.ρ.p*P.k)*Real.log s : ℝ) := by
  obtain ⟨Q,a,hQ,ha,h₀,h₁,h⟩ := B.regular_equation hin hout
  refine ⟨Q,a,hQ,ha,h₀,h₁,?_⟩
  have hv : Tendsto (fun s => ((f s / s^P.ρ.val - 1 : ℝ) : ℂ)) right (𝓝 0) := by
    simpa only [comp_def,sub_self,Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp (hf.sub_const 1)
  filter_upwards [(single_right.prodMk hv).eventually h,he,eventually_mem_nhdsWithin] with s h he hs
  have hy : s^P.ρ.val*(1+(f s / s^P.ρ.val - 1)) = f s := by
    field_simp [(Real.rpow_pos_of_pos hs P.ρ.val).ne']
    ring
  have hh := h rfl
  simp only [Complex.ofReal_re,hy] at hh
  rw [hh,Complex.ofReal_mul]
  congr 1
  rw [Complex.ofReal_add] at he
  linear_combination -he

lemma of_inverse (hf : Tendsto (fun s => f s / s^P.ρ.val) right (𝓝 1))
    {Q G : X → ℂ → ℂ} (hG : InParam G) (ht : Tendsto (fun x => G x 0) (orthant 1) (𝓝 0))
    (h : ∀ᶠ p in joint 1, G p.1 (Q p.1 p.2) = p.2)
    (he : ∀ᶠ s in right, Q (fun _ => s) ((f s / s^P.ρ.val - 1 : ℝ) : ℂ) =
      (s^(P.ρ.p*P.k)*Real.log s : ℝ)) : Nonempty (PowerLog f) := by
  let m := P.ρ.p*P.k
  have hm : 0 < m := Nat.mul_pos P.ρ.pp P.rank
  let F := fun x z => 1 + G x z
  have hF : InParam F := (InParam.lift (InChamber.const 1)).add hG
  have hlim : Tendsto (fun x => F x 0) (orthant 1) (𝓝 1) := by
    simpa [F] using ht.const_add 1
  refine ⟨⟨P.ρ.val,1,m,P.ρ.pos,zero_lt_one,Nat.cast_pos.mpr hm,F,hF,1,zero_lt_one,
    by simpa using hlim,?_⟩⟩
  have hv : Tendsto (fun s => ((f s / s^P.ρ.val - 1 : ℝ) : ℂ)) right (𝓝 0) := by
    simpa only [comp_def,sub_self,Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp (hf.sub_const 1)
  filter_upwards [(single_right.prodMk hv).eventually h,he,eventually_mem_nhdsWithin] with s h he hs
  rw [he] at h
  simp only [F,Real.rpow_one,Real.rpow_natCast,m,h]
  push_cast
  have hn : ((s^P.ρ.val : ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hs _).ne'
  field_simp
  ring

end Action
end Dulac.Saddle.Resonance
