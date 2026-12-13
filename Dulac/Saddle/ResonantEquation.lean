module

public import Dulac.Saddle.ResonantIntegral
public import Dulac.Scales.Values
public import Dulac.Algebra.Implicit

@[expose] public section

/-! # The regular scalar equation retaining the logarithmic parameter -/

open Filter Set Function Dulac.Algebra Dulac.ReturnMap
open scoped Topology NNReal

noncomputable section
namespace Dulac.Saddle.Resonance

abbrev X := Algebra.Point 1

lemma chamber_coord : InChamber (fun x : X => (x 0 : ℂ)) := by
  apply (InChamber.power (fun _ : Fin 1 => 1)).congr
  exact .of_forall fun x => by simp [physicalPower,monomial]

lemma coord_tends : Tendsto (fun x : X => (x 0 : ℂ)) (orthant 1) (𝓝 0) :=
  Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_coord _)

lemma chamber_real {f : ℝ → ℝ} (h : AnalyticAt ℝ f 0) :
    InChamber (fun x : X => (f (x 0) : ℂ)) := by
  obtain ⟨g,hg,he⟩ := Scales.extend_real h
  exact (chamber_coord.analytic_comp (by rwa [chamber_coord.constant_eq coord_tends])).congr
    ((tendsto_coord 0).eventually he)

lemma shift {f : X → ℂ} (hf : InChamber f) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ W : X → ℂ → ℂ, InParam W ∧
      (∀ᶠ p in joint 1, p.2.im = 0 → W p.1 p.2 = f (fun _ => (p.1 0)^ρ * (1+p.2.re))) ∧
      Tendsto (fun x => deriv (W x) 0) (orthant 1) (𝓝 0) := by
  let b : Exponent 1 := fun _ => ⟨ρ,hρ.le⟩
  have hb : b ≠ 0 := by
    intro he
    exact hρ.ne' (congrArg (fun a : Exponent 1 => (a 0 : ℝ)) he)
  obtain ⟨W,hW,he,hd⟩ := hf.shift_power b hb (c := 1) zero_lt_one
  refine ⟨W,hW,?_,hd⟩
  filter_upwards [he] with p he hp
  simpa [monomial,show (b 0:ℝ) = ρ from rfl] using he hp

lemma root_pow (ρ : Finite.Rational) {s : ℝ} (hs : 0 < s) :
    (s^ρ.val)^ρ.q = s^ρ.p := by
  rw [←Real.rpow_mul_natCast hs.le,Finite.Rational.val,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr ρ.qp.ne'),Real.rpow_natCast]

def eqn (m n : ℕ) (W R : X → ℂ → ℂ) (x : X) (z : ℂ) :=
  W x z * ((1+z)^n)⁻¹ - W x 0 + (x 0 : ℂ)^m * R x z

lemma eqn_param {W R : X → ℂ → ℂ} (hW : InParam W) (hR : InParam R) (m n : ℕ) :
    InParam (eqn m n W R) := by
  have ht : AnalyticAt ℂ (fun z : ℂ => ((1+z)^n)⁻¹) 0 :=
    ((analyticAt_const.add analyticAt_id).pow _).inv (by simp)
  exact ((hW.mul (InParam.analytic ht)).sub (InParam.lift hW.zero)).add
    ((InParam.lift (chamber_coord.analytic_comp (analyticAt_id.pow _))).mul hR)

theorem jet {W R : X → ℂ → ℂ} (hW : InParam W) (hR : InParam R) {m n : ℕ}
    (hm : 0 < m) {a : ℂ} (h₀ : Tendsto (fun x => W x 0) (orthant 1) (𝓝 a))
    (h₁ : Tendsto (fun x => deriv (W x) 0) (orthant 1) (𝓝 0)) :
    Tendsto (fun x => eqn m n W R x 0) (orthant 1) (𝓝 0) ∧
      Tendsto (fun x => deriv (eqn m n W R x) 0) (orthant 1) (𝓝 (a*(-(n:ℂ)))) := by
  have ht : Tendsto (fun x : X => (x 0 : ℂ)^m) (orthant 1) (𝓝 0) := by
    simpa [hm.ne'] using coord_tends.pow m
  constructor
  · simpa [eqn] using ht.mul hR.zero.tendsto_constant
  have hd : HasDerivAt (fun z : ℂ => ((1+z)^n)⁻¹) (-(n:ℂ)) 0 := by
    simpa using (((hasDerivAt_id (0:ℂ)).const_add 1).fun_pow n).fun_inv (by simp)
  have h := (h₁.add (h₀.mul_const (-(n:ℂ)))).add (ht.mul hR.derivative.tendsto_constant)
  simp only [zero_add,zero_mul,add_zero] at h
  refine h.congr' ?_
  filter_upwards [hW.differentiable,hR.differentiable] with x hw hr
  have he := (((hw.hasDerivAt.fun_mul hd).sub_const (W x 0)).fun_add
    (hr.hasDerivAt.const_mul ((x 0:ℂ)^m))).deriv
  change deriv (eqn m n W R x) 0 = _ at he
  simpa using he.symm

end Dulac.Saddle.Resonance
