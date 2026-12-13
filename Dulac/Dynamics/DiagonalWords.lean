module

public import Dulac.Dynamics.LocalWords
public import Dulac.Surface.Crossing

@[expose] public section

/-!
# Linear change of coordinates in the local passage property
-/

namespace Dulac.Surface

open Set Function Filter
open scoped Topology

variable {Y : Plane → Plane} (L : Plane ≃L[ℝ] Plane)

theorem Approaches.map {l : Filter ℝ} {γ : ℝ → Plane} (h : Approaches Y l γ) :
    Approaches (L ∘ Y ∘ L.symm) l (L ∘ γ) := by
  constructor
  · simpa only [map_zero] using L.continuous.continuousAt.tendsto.comp h.1
  filter_upwards [h.2] with t ht
  simp only [comp_apply,L.symm_apply_apply]
  exact ⟨L.hasFDerivAt.comp_hasDerivAt t ht.1, by simpa using ht.2⟩

theorem TransverseArc.map {σ : ℝ → Plane} (h : TransverseArc Y σ) :
    TransverseArc (L ∘ Y ∘ L.symm) (L ∘ σ) := by
  refine ⟨(L.analyticAt _).comp h.1,?_⟩
  rw [(L.hasFDerivAt.comp_hasDerivAt 0 h.1.differentiableAt.hasDerivAt).deriv]
  simp only [comp_apply,L.symm_apply_apply]
  exact (independent_det _ _).mp (((independent_det _ _).mpr h.2).map L.toContinuousLinearMap L.injective)

theorem LocalWords.of_linear (h : LocalWords (L ∘ Y ∘ L.symm)) : LocalWords Y := by
  obtain ⟨W,hW,I,O,hI,hO,hletter⟩ := h
  have he : L ⁻¹' W ∈ 𝓝 0 := L.continuous.continuousAt (by simpa using hW)
  refine ⟨L ⁻¹' W,he,L ⁻¹' I,L ⁻¹' O,fun _ h => hI _ (h.map L),
    fun _ h => hO _ (h.map L),?_⟩
  intro σ τ hσ hτ h₁ h₂
  obtain ⟨w,hw,hpass⟩ := hletter _ _ (hσ.map L) (hτ.map L) h₁ h₂
  refine ⟨w,hw,?_⟩
  filter_upwards [hpass] with st hst hr
  exact hst (hr.image (f := L) (fun _ h => h)
    (fun u _ => ⟨L.toContinuousLinearMap,L.hasFDerivAt,by simp⟩))

/-- Analytic local passage property for a saddle or a saddle-node
with an isolated equilibrium, in ordered diagonal coordinates. -/
def ElementaryWords : Prop :=
  ∀ (Y : Plane → Plane) (a b : ℝ), AnalyticAt ℝ Y 0 → Y 0 = 0 →
    (∀ᶠ y in 𝓝 (0:Plane), Y y = 0 → y = 0) →
    a ≠ 0 → a*b ≤ 0 → (∀ v, fderiv ℝ Y 0 v = (a*v.1,b*v.2)) → LocalWords Y

end Dulac.Surface
