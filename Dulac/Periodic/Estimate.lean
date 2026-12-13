module

public import Dulac.Periodic.Approx

@[expose] public section

/-! # A bound for the monodromy displacement at each finite order -/

open Filter Set Function Dulac.Saddle Dulac.Saddle.Axis
open scoped Topology ContDiff

noncomputable section
namespace Dulac.Periodic

variable {G : Z → Z} {ρ : Finite.Rational} {m : ℕ}

private def rot (a t : ℝ) : ℂ := Complex.exp ((a:ℂ) * t * Complex.I)

private lemma drot (a t : ℝ) :
    HasDerivAt (rot a) (rot a t * ((a:ℂ)*Complex.I)) t := by
  have h := ((((hasDerivAt_id (t:ℂ)).const_mul (a:ℂ)).mul_const Complex.I).cexp).comp_ofReal
  change HasDerivAt (rot a) _ t at h
  simpa [rot] using h

private lemma nrot (a t : ℝ) : ‖rot a t‖ = 1 := by simp [rot,Complex.norm_exp]

lemma first {ψ : ℝ → Z} (h₁ : ∀ z, (G z).1 = z.1)
    (hd : ∀ t ∈ Icc 0 (period ρ), HasDerivAt ψ (Complex.I • G (ψ t)) t) :
    (ψ (period ρ)).1 = (ψ 0).1 ∧ ∀ t ∈ Icc 0 (period ρ), ‖(ψ t).1‖ = ‖(ψ 0).1‖ := by
  let g := fun t => rot (-1) t * (ψ t).1
  have hg (t : ℝ) (ht : t ∈ Icc 0 (period ρ)) : HasDerivAt g 0 t := by
    have h := (drot (-1) t).fun_mul (hd t ht).fst
    apply h.congr_deriv
    simp [h₁]
    ring
  have h := constant_of_has_deriv_right_zero (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hg t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
  constructor
  · have he := h (period ρ) ⟨(period_pos ρ).le,le_rfl⟩
    simpa [g,rot,Complex.exp_neg,period_exp] using he
  · intro t ht
    simpa only [g,norm_mul,nrot,one_mul] using congrArg norm (h t ht)

lemma Approx.chord (A : Approx G ρ.val m) :
    ∃ U ∈ 𝓝 (0:Z), ∀ x ∈ U, ∀ y ∈ U, x.1 = y.1 → ‖x - y‖ ≤ 2 * ‖A.g x - A.g y‖ := by
  have hs := (A.analytic.contDiffAt (n := ω)).hasStrictFDerivAt (by simp)
  obtain ⟨U,hU,h⟩ := hs.approximates_deriv_on_nhds (c := 1/2) (.inr (by norm_num))
  refine ⟨U,hU,fun x hx y hy he => ?_⟩
  have hn : ‖x-y‖ = ‖x.2-y.2‖ := by simp [Prod.norm_def,he]
  have hh : ‖A.g x - A.g y - (x.2-y.2)‖ ≤ 1/2 * ‖x-y‖ := by
    simpa [A.tangent] using h x hx y hy
  linarith [norm_sub_norm_le (x.2-y.2) (A.g x-A.g y),
    norm_sub_rev (x.2-y.2) (A.g x-A.g y)]

theorem Approx.estimate (A : Approx G ρ.val m) (h₁ : ∀ z, (G z).1 = z.1)
    (ψ : Z × ℝ → Z) (hψ : ∀ t ∈ Icc 0 (period ρ), ψ (0,t) = 0 ∧ AnalyticAt ℝ ψ (0,t))
    (hd : ∀ᶠ z in 𝓝 0, ψ (z,0) = z ∧ ∀ t ∈ Icc 0 (period ρ),
      HasDerivAt (fun u => ψ (z,u)) (Complex.I • G (ψ (z,t))) t) :
    ∃ C, ∀ᶠ z in 𝓝 0, ‖ψ (z,period ρ) - z‖ ≤ ‖z.1‖^m * C := by
  let T := period ρ
  let K := ‖A.R 0‖ + 1
  obtain ⟨U,hU,hch⟩ := A.chord
  let S := {z | z ∈ U ∧ AnalyticAt ℂ A.g z ∧ ‖A.R z‖ < K ∧
    fderiv ℂ A.g z (G z) = -(ρ.val:ℂ) * A.g z + z.1^m * A.R z}
  have hS : S ∈ 𝓝 0 := inter_mem hU (A.analytic.eventually_analyticAt.and
    ((A.regular.continuousAt.norm.eventually_lt continuousAt_const (lt_add_one _)).and A.eqn))
  have hall : ∀ᶠ z in 𝓝 0, ∀ t ∈ Icc 0 T, ψ (z,t) ∈ S := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hh := (hψ t ht).2.continuousAt.tendsto
    rw [(hψ t ht).1] at hh
    exact hh hS
  refine ⟨2*K*T,?_⟩
  filter_upwards [hd,hall,hU] with z h hS hz
  obtain ⟨hx,hx'⟩ := first h₁ h.2
  rw [h.1] at hx hx'
  let g := fun t => rot ρ.val t * A.g (ψ (z,t))
  let v := fun t => rot ρ.val t * Complex.I * (ψ (z,t)).1^m * A.R (ψ (z,t))
  have hv (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt g (v t) t := by
    have hh := (((hS t ht).2.1.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
      (f := fun t => ψ (z,t)) t (h.2 t ht))
    apply ((drot ρ.val t).fun_mul hh).congr_deriv
    change _ * _ + _ * fderiv ℂ A.g _ (Complex.I • G _) = _
    rw [map_smul,(hS t ht).2.2.2]
    dsimp [v]
    ring
  have hb (t : ℝ) (ht : t ∈ Ico 0 T) : ‖v t‖ ≤ ‖z.1‖^m * K := by
    simp only [v,norm_mul,nrot,Complex.norm_I,one_mul,norm_pow,hx' t (Ico_subset_Icc_self ht)]
    gcongr
    exact (hS t (Ico_subset_Icc_self ht)).2.2.1.le
  have hT : T ∈ Icc 0 T := ⟨(period_pos ρ).le,le_rfl⟩
  have he := norm_image_sub_le_of_norm_deriv_le_segment' (fun t ht => (hv t ht).hasDerivWithinAt) hb T hT
  simp [g,T,rot,h.1,period_exp_slope] at he
  exact (hch _ (hS T hT).1 _ hz hx).trans (by unfold T; linarith)

end Dulac.Periodic
