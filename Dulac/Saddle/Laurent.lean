module

public import Dulac.Saddle.ResonantChannels
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section

/-!
# Laurent truncation of the first integral

On monomials of degree below the rank, the Euler operator
less the rank is invertible. At the rank itself, the missing
coefficient is supplied by the logarithmic residue.
-/

namespace Dulac.Saddle.Resonance

open Filter Axis
open scoped Topology

noncomputable section

private theorem divide {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ ∀ x, f x = f 0 + x * g x := by
  obtain ⟨p,hp⟩ := hf
  refine ⟨dslope f 0,⟨p.fslope,hp.has_fpower_series_dslope_fslope⟩,fun x => ?_⟩
  have h := sub_smul_dslope f 0 x
  simp only [sub_zero,smul_eq_mul] at h
  linarith

theorem laurent (k : ℕ) {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) :
    ∃ (a : ℝ → ℝ) (μ : ℝ) (h : ℝ → ℝ), (∀ x, AnalyticAt ℝ a x) ∧ AnalyticAt ℝ h 0 ∧
      ∀ x, x*deriv a x - k*a x + μ*x^k + x^(k+1)*h x = g x := by
  induction k generalizing g with
  | zero =>
    obtain ⟨h,hh,he⟩ := divide hg
    exact ⟨fun _ => 0,g 0,h,fun _ => analyticAt_const,hh,by simpa using fun x => (he x).symm⟩
  | succ k ih =>
    obtain ⟨f,hf,he⟩ := divide hg
    obtain ⟨b,μ,h,hb,hh,he'⟩ := ih hf
    let a := fun x => x*b x - g 0 / (k+1)
    have ha (x : ℝ) : AnalyticAt ℝ a x := (analyticAt_id.mul (hb x)).sub analyticAt_const
    refine ⟨a,μ,h,ha,hh,fun x => ?_⟩
    have hd : deriv a x = 1*b x + x*deriv b x :=
      (((hasDerivAt_id' x).mul (hb x).differentiableAt.hasDerivAt).sub_const _).deriv
    have hconst := mul_div_cancel₀ (g 0) (show (k:ℝ)+1 ≠ 0 by positivity)
    rw [hd,he x]
    simp only [a,Nat.cast_add,Nat.cast_one,pow_succ]
    linear_combination x * he' x + hconst

variable (ρ : Finite.Rational) (k : ℕ) (b : ℝ → ℝ) (f : Point → ℝ)

def coefficient (z : Point) :=
  let w := Channel.base ρ z
  b w + w^(k+1) * f z

theorem base_zero : Channel.base ρ 0 = 0 := by simp [Channel.base,Finite.term,ρ.pp.ne']

theorem coefficient_zero : coefficient ρ k b f 0 = b 0 := by simp [coefficient,base_zero]

theorem coefficient_analytic (hb : AnalyticAt ℝ b 0) (hf : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (coefficient ρ k b f) 0 := by
  have h : AnalyticAt ℝ (Channel.base ρ) 0 := Finite.analytic_term _ _ _
  exact (hb.comp_of_eq h (base_zero ρ)).add ((h.pow _).mul hf)

/-- Unscaled source and coupling before taking Taylor series. -/
theorem laurent_data (hk : 0 < k) (hb : AnalyticAt ℝ b 0) (h₀ : b 0 ≠ 0)
    (hf : AnalyticAt ℝ f 0) :
    ∃ (a : ℝ → ℝ) (μ : ℝ) (s c : Point → ℝ), (∀ x, AnalyticAt ℝ a x) ∧ a 0 ≠ 0 ∧
      AnalyticAt ℝ s 0 ∧ AnalyticAt ℝ c 0 ∧ ∀ᶠ z in 𝓝 0, let w := Channel.base ρ z
        let u := coefficient ρ k b f z
        b 0 = u*(1-w*c z) ∧ 1 + ρ.q*u*(w*deriv a w-k*a w + μ*w^k + w^(k+1)*s z) = 0 := by
  let W := Channel.base ρ
  let U := coefficient ρ k b f
  let g := fun x => -1 / ((ρ.q:ℝ) * b x)
  have hq : (ρ.q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ρ.qp.ne'
  have hg : AnalyticAt ℝ g 0 := analyticAt_const.div (analyticAt_const.mul hb) (mul_ne_zero hq h₀)
  obtain ⟨a,μ,h,ha,hh,he⟩ := laurent k hg
  have ha₀ : a 0 ≠ 0 := by
    intro hz
    have he := he 0
    simp [hz,hk.ne',g] at he
    exact div_ne_zero (by norm_num) (mul_ne_zero hq h₀) he.symm
  obtain ⟨d,hd,hd'⟩ := divide hb
  let s := fun z => h (W z) - g (W z) * f z / U z
  let c := fun z => (d (W z) + W z^k * f z) / U z
  have hW : AnalyticAt ℝ W 0 := Finite.analytic_term _ _ _
  have hz : W 0 = 0 := base_zero ρ
  have hU := coefficient_analytic ρ k b f hb hf
  have hu : U 0 ≠ 0 := by simpa [U,coefficient_zero] using h₀
  have hs : AnalyticAt ℝ s 0 :=
    (hh.comp_of_eq hW hz).sub (((hg.comp_of_eq hW hz).mul hf).div hU hu)
  have hc : AnalyticAt ℝ c 0 := ((hd.comp_of_eq hW hz).add ((hW.pow k).mul hf)).div hU hu
  refine ⟨a,μ,s,c,ha,ha₀,hs,hc,?_⟩
  have hb' : ∀ᶠ z in 𝓝 (0:Point), b (W z) ≠ 0 :=
    (hb.comp_of_eq hW hz).continuousAt.eventually_ne (by simpa [hz] using h₀)
  filter_upwards [hU.continuousAt.eventually_ne hu,hb'] with z hu' hb'
  change U z ≠ 0 at hu'
  let w := W z
  have hU' : U z = b w + w^(k+1)*f z := rfl
  have hg' : (ρ.q:ℝ)*b w*g w = -1 := mul_div_cancel₀ _ (mul_ne_zero hq hb')
  have hs' : U z * s z = U z * h w - g w * f z := by
    rw [show s z = h w - g w * f z / U z from rfl,mul_sub,mul_div_cancel₀ _ hu']
  have hc' : U z * c z = d w + w^k*f z := mul_div_cancel₀ _ hu'
  change b 0 = U z*(1-w*c z) ∧ 1 + ρ.q*U z*(w*deriv a w-k*a w + μ*w^k + w^(k+1)*s z) = 0
  constructor
  · linear_combination w * hc' - hU' - hd' w
  · linear_combination (ρ.q:ℝ)*U z*he w + ρ.q*w^(k+1)*hs' + ρ.q*g w*hU' + hg'

end
end Dulac.Saddle.Resonance
