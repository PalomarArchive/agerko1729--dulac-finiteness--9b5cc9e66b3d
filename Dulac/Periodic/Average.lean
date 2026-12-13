module

public import Dulac.Periodic.Transport

@[expose] public section

/-!
# The analytic eigenfunction

The linearized equations at the equilibrium integrate exactly.
This computes the differential of the average and fixes its
normalizing constant.
-/

namespace Dulac.Periodic

open Filter Set Function Saddle
open scoped Topology

noncomputable section

variable {G : Z → Z} {u : Z × ℝ → State} {z : Z}

def linear_state (r : ℝ) (v : Z) (t : ℝ) : State :=
  ((wave 1 t * v.1,wave (-r) t * v.2),Complex.I * t * (wave (-r) t * v.2))

theorem linear_state_derivative (r : ℝ) (v : Z) (t : ℝ) (hg : AnalyticAt ℂ G 0)
    (hd : ∀ v, fderiv ℂ G 0 v = (v.1,-(r:ℂ)*v.2)) :
    HasDerivAt (linear_state r v) (fderiv ℝ (imaginary r G) 0 (linear_state r v t)) t := by
  have hx := (wave_derivative 1 t).mul_const v.1
  have hy := (wave_derivative (-r) t).mul_const v.2
  have hw := ((hasDerivAt_id' t).ofReal_comp.const_mul Complex.I).mul hy
  rw [imaginary_derivative _ (p := 0) hg,lifted_derivative _ (p := 0) hg]
  refine ((hx.prodMk hy).prodMk hw).congr_deriv ?_
  simp [linear_state,hd,mul_assoc]
  ring

theorem variation_zero (ρ : Finite.Rational) (v : Z)
    (hg : AnalyticAt ℂ G 0) (hd : ∀ v, fderiv ℂ G 0 v = (v.1,-(ρ.val:ℂ)*v.2))
    (hz : ∀ t ∈ Icc 0 (period ρ), u (0,t) = 0)
    (hu : ∀ᶠ q in 𝓝 0, Regular ρ.val G (period ρ) u q) :
    (variation u 0 v (period ρ)).2 = Complex.I * period ρ * v.2 := by
  have h := compare (period_pos ρ).le hu (g := linear_state ρ.val v) (v := v)
    (fun t ht => by rw [hz t ht]; exact linear_state_derivative _ _ _ hg hd)
    (by simp [linear_state])
  rw [h]
  simp [linear_state,wave_period]

def average (u : Z × ℝ → State) (T : ℝ) (z : Z) := (Complex.I * T)⁻¹ * (u (z,T)).2

theorem average_analytic {T : ℝ} (hu : AnalyticAt ℝ u (z,T)) : AnalyticAt ℝ (average u T) z :=
  analyticAt_const.mul (analyticAt_snd.comp (hu.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl))

theorem average_derivative {T : ℝ} (hu : AnalyticAt ℝ u (z,T)) (v : Z) :
    fderiv ℝ (average u T) z v = (Complex.I * T)⁻¹ * (variation u z v T).2 := by
  have he := hu.differentiableAt.hasFDerivAt.comp z
    ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const T z))
  exact congrArg (fun A : Z →L[ℝ] ℂ => A v) (he.snd.const_mul (Complex.I * T)⁻¹).fderiv

theorem eigenfunction (ρ : Finite.Rational) (hg : AnalyticAt ℂ G 0) (h₀ : G 0 = 0)
    (hd : ∀ v, fderiv ℂ G 0 v = (v.1,-(ρ.val:ℂ)*v.2)) (hc : Closes G (period ρ)) :
    ∃ f : Z → ℂ, AnalyticAt ℝ f 0 ∧ f 0 = 0 ∧ (∀ v, fderiv ℝ f 0 v = v.2) ∧
      ∀ᶠ z in 𝓝 0, fderiv ℝ f z (G z) = -(ρ.val:ℂ) * f z := by
  have hT := period_pos ρ
  have hm := right_mem_Icc.mpr hT.le
  obtain ⟨u,hz,hu⟩ := exists_flow ρ.val hg h₀ hT.le
  have ha := (hu.self_of_nhds.2 _ hm).1
  refine ⟨average u (period ρ),average_analytic ha,by simp [average,hz _ hm],?_,?_⟩
  · intro v
    rw [average_derivative ha,variation_zero ρ v hg hd hz hu,← mul_assoc,inv_mul_cancel₀,one_mul]
    exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hT.ne')
  filter_upwards [hu.eventually_nhds,closes_flow hc hz hu] with z hh he
  rw [average_derivative (hh.self_of_nhds.2 _ hm).1,movement ρ hh he,average]
  ring

end
end Dulac.Periodic
