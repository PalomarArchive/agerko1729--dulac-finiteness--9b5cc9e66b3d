module

public import Dulac.Periodic.Augment

@[expose] public section

/-!
# Transport of the averaged coordinate

The commuting real field gives one solution of the variational
equation. Subtracting the purely vertical solution enforces the
initial condition from the zero section.
-/

namespace Dulac.Periodic

open Filter Set Function Saddle
open scoped Topology

noncomputable section

variable {r T : ℝ} {G : Z → Z} {u : Z × ℝ → State} {z v : Z}

theorem compare (hT : 0 ≤ T) (hu : ∀ᶠ q in 𝓝 z, Regular r G T u q) {g : ℝ → State}
    (hg : ∀ t ∈ Icc 0 T, HasDerivAt g (fderiv ℝ (imaginary r G) (u (z,t)) (g t)) t)
    (hg₀ : g 0 = (v,0)) : variation u z v T = g T := by
  have h := hu.self_of_nhds
  have hγ : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => u (z,s)) (imaginary r G (u (z,t))) t ∧
      AnalyticAt ℝ (imaginary r G) (u (z,t)) :=
    fun t ht => ⟨(h.2 t ht).2.1,imaginary_analytic r (h.2 t ht).2.2⟩
  have hv : ∀ t ∈ Icc 0 T, HasDerivAt (variation u z v)
      (fderiv ℝ (imaginary r G) (u (z,t)) (variation u z v t)) t :=
    fun t ht => variation_derivative v (hγ t ht).2.differentiableAt
      (hu.mono fun _ h => ⟨(h.2 t ht).1,(h.2 t ht).2.1⟩)
  refine variation_unique (γ := fun t => u (z,t)) hγ hv hg ?_ (right_mem_Icc.mpr hT)
  have he : (fun q => u (q,0)) =ᶠ[𝓝 z] (fun q => (q,0)) := hu.mono fun _ h => h.1
  rw [variation_eq (h.2 _ (left_mem_Icc.mpr hT)).1.differentiableAt,he.fderiv_eq,hg₀]
  exact congrArg (fun A : Z →L[ℝ] State => A v)
    ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const (0:ℂ) z)).fderiv

def wave (r t : ℝ) := Complex.exp ((r:ℂ)*t*Complex.I)

theorem wave_derivative (r t : ℝ) :
    HasDerivAt (wave r) (Complex.I * r * wave r t) t := by
  have h := (((hasDerivAt_id' t).ofReal_comp.const_mul (r:ℂ)).mul_const Complex.I).cexp
  exact h.congr_deriv (by simp only [Complex.ofReal_one,wave]; ring)

@[simp] theorem wave_zero (r : ℝ) : wave r 0 = 1 := by simp [wave]

theorem wave_period (ρ : Finite.Rational) : wave (-ρ.val) (period ρ) = 1 := by
  simp [wave,Complex.exp_neg,period_exp_slope]

def correction (r : ℝ) (z : ℂ) (t : ℝ) : State := (0,wave (-r) t * z)

theorem correction_derivative {p : State} (r t : ℝ) (z : ℂ) (hg : AnalyticAt ℂ G p.1) :
    HasDerivAt (correction r z) (fderiv ℝ (imaginary r G) p (correction r z t)) t := by
  have h := (hasDerivAt_const t (0:Z)).prodMk ((wave_derivative (-r) t).mul_const z)
  rw [imaginary_derivative _ hg,lifted_derivative _ hg]
  exact h.congr_deriv (by simp [correction,mul_assoc])

theorem movement (ρ : Finite.Rational) (hu : ∀ᶠ q in 𝓝 z, Regular ρ.val G (period ρ) u q)
    (hc : (u (z,period ρ)).1 = z) :
    (variation u z (G z) (period ρ)).2 = -(ρ.val:ℂ)*(u (z,period ρ)).2 := by
  let g := fun t => lifted ρ.val G (u (z,t)) - correction ρ.val z.2 t
  have h := hu.self_of_nhds
  have h₀ : g 0 = (G z,0) := by simp [g,h.1,lifted,correction]
  have hd (t : ℝ) (ht : t ∈ Icc 0 (period ρ)) :
      HasDerivAt g (fderiv ℝ (imaginary ρ.val G) (u (z,t)) (g t)) t := by
    obtain ⟨_,he,hG⟩ := h.2 t ht
    have ha : AnalyticAt ℝ (lifted ρ.val G) (u (z,t)) :=
      (lifted_analytic ρ.val hG).restrictScalars
    have hh := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt t he
    rw [commute _ hG] at hh
    exact (hh.sub (correction_derivative ρ.val t z.2 hG)).congr_deriv (map_sub _ _ _).symm
  rw [compare (period_pos ρ).le hu hd h₀]
  simp [g,lifted,correction,hc,wave_period]

end
end Dulac.Periodic
