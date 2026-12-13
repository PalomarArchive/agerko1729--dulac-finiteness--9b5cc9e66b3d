module

public import Dulac.Flow.GermAlong
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

/-!
# The variational equation for analytic families

The derivative of a family of solutions in its parameter
direction solves the linearized equation. Uniqueness follows
by adjoining the variational vector to the original state.
-/

namespace Dulac.Periodic

open Filter Set Function
open scoped Topology ContDiff

noncomputable section

variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {u : A × ℝ → E} {p : A} {t : ℝ}

def variation (u : A × ℝ → E) (p v : A) (t : ℝ) := fderiv ℝ u (p,t) (v,0)

theorem variation_eq (h : DifferentiableAt ℝ u (p,t)) (v : A) :
    variation u p v t = fderiv ℝ (fun q => u (q,t)) p v := by
  have he := (h.hasFDerivAt.comp p ((hasFDerivAt_id (𝕜 := ℝ) p).prodMk (hasFDerivAt_const t p))).fderiv
  exact (congrArg (fun l : A →L[ℝ] E => l v) he).symm

theorem time_derivative (h : DifferentiableAt ℝ u (p,t)) :
    HasDerivAt (fun s => u (p,s)) (fderiv ℝ u (p,t) (0,1)) t :=
  h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t p).prodMk (hasDerivAt_id' t))

variable [CompleteSpace E] {X : E → E}

theorem variation_derivative (v : A) (hX : DifferentiableAt ℝ X (u (p,t)))
    (hu : ∀ᶠ q in 𝓝 p, AnalyticAt ℝ u (q,t) ∧ HasDerivAt (fun s => u (q,s)) (X (u (q,t))) t) :
    HasDerivAt (variation u p v) (fderiv ℝ X (u (p,t)) (variation u p v t)) t := by
  have h := hu.self_of_nhds.1
  let K (w x : A × ℝ) := fderiv ℝ u x w
  have hK (w : A × ℝ) : HasFDerivAt (K w)
      ((ContinuousLinearMap.apply ℝ E w).comp (fderiv ℝ (fderiv ℝ u) (p,t))) (p,t) :=
    (ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp _ h.fderiv.differentiableAt.hasFDerivAt
  have he : (fun q => K (0,1) (q,t)) =ᶠ[𝓝 p] (fun q => X (u (q,t))) :=
    hu.mono fun _ h => (time_derivative h.1.differentiableAt).unique h.2
  have h₁ := (hK (0,1)).comp p ((hasFDerivAt_id (𝕜 := ℝ) p).prodMk (hasFDerivAt_const t p))
  have h₂ := (hX.hasFDerivAt.comp _ h.differentiableAt.hasFDerivAt).comp p
    ((hasFDerivAt_id (𝕜 := ℝ) p).prodMk (hasFDerivAt_const t p))
  have hv := congrArg (fun l : A →L[ℝ] E => l v) (h₁.unique (h₂.congr_of_eventuallyEq he))
  have ht := (hK (v,0)).comp_hasDerivAt t ((hasDerivAt_const t p).prodMk (hasDerivAt_id' t))
  refine ht.congr_deriv ?_
  exact ((h.contDiffAt (n := ω)).isSymmSndFDerivAt_of_omega (0,1) (v,0)).trans hv

theorem variation_unique {T : ℝ} {γ f g : ℝ → E}
    (hγ : ∀ t ∈ Icc 0 T, HasDerivAt γ (X (γ t)) t ∧ AnalyticAt ℝ X (γ t))
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (fderiv ℝ X (γ t) (f t)) t)
    (hg : ∀ t ∈ Icc 0 T, HasDerivAt g (fderiv ℝ X (γ t) (g t)) t)
    (h₀ : f 0 = g 0) : EqOn f g (Icc 0 T) := by
  let H (q : ℝ × (E × E)) := (X q.2.1,fderiv ℝ X q.2.1 q.2.2)
  have hsol {k : ℝ → E} (h : ∀ t ∈ Icc 0 T, HasDerivAt k (fderiv ℝ X (γ t) (k t)) t) :
      ∀ t ∈ Icc 0 T, GermFlow.Solution H 0 (fun s => (γ s,k s)) t := by
    intro t ht
    obtain ⟨hd,hX⟩ := hγ t ht
    have ha : AnalyticAt ℝ (fun q : ℝ × (E × E) => q.2.1) (0,(γ t,k t)) :=
      analyticAt_fst.comp analyticAt_snd
    have hb : AnalyticAt ℝ (fun q : ℝ × (E × E) => q.2.2) (0,(γ t,k t)) :=
      analyticAt_snd.comp analyticAt_snd
    exact ⟨hd.prodMk (h t ht),(hX.comp_of_eq ha rfl).prod
      (((hX.fderiv.comp_of_eq ha rfl).contDiffAt (n := ω)).clm_apply hb.contDiffAt).analyticAt⟩
  have he := GermFlow.Solution.unique (hsol hf) (hsol hg) (Prod.ext rfl h₀)
  exact fun _ ht => congrArg Prod.snd (he ht)

end
end Dulac.Periodic
