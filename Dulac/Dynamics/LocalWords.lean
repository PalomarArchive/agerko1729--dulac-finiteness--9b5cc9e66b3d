module

public import Dulac.Dynamics.Transitions
public import Dulac.Dynamics.Collar
public import Dulac.ReturnMap.PowerLetter

@[expose] public section

/-!
# The local passage property at an elementary vertex

The planar criterion concerns only regular solution tails and
pairs of transverse section points joined by a confined trajectory.
It asserts a one-sided germ identity for all such pairs near the
two section origins. It does not require the ambient phase space
to contain either whole section.
-/

namespace Dulac.Surface

open Set Filter Function ReturnMap
open scoped Topology

def Approaches (Y : Plane → Plane) (l : Filter ℝ) (γ : ℝ → Plane) : Prop :=
  Tendsto γ l (𝓝 0) ∧ ∀ᶠ t in l, HasDerivAt γ (Y (γ t)) t ∧ Y (γ t) ≠ 0

def TransverseArc (Y : Plane → Plane) (σ : ℝ → Plane) : Prop :=
  AnalyticAt ℝ σ 0 ∧ det (Y (σ 0)) (deriv σ 0) ≠ 0

def PassageWord (Y : Plane → Plane) (W : Set Plane) (σ τ : ℝ → Plane) : Prop :=
  ∃ w : Word, (∀ l ∈ w, Admissible l) ∧
    ∀ᶠ st in right ×ˢ right, Runs Y W (σ st.1) (τ st.2) → w.run st.1 = st.2

/-- Coordinates and orientations of the incident sections are arbitrary. -/
def LocalWords (Y : Plane → Plane) : Prop :=
  ∃ W ∈ 𝓝 (0:Plane), ∃ I O : Set Plane,
    (∀ γ, Approaches Y atTop γ → ∀ᶠ t in atTop, γ t ∈ I) ∧
    (∀ γ, Approaches Y atBot γ → ∀ᶠ t in atBot, γ t ∈ O) ∧
    ∀ σ τ, TransverseArc Y σ → TransverseArc Y τ → σ 0 ∈ I → τ 0 ∈ O → PassageWord Y W σ τ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : E → E} {C D : Set E} {x y : E}

theorem Runs.mono (h : Runs X D x y) (hs : D ⊆ C) : Runs X C x y := by
  obtain ⟨T,γ,ht,h₀,h₁,h⟩ := h
  exact ⟨T,γ,ht,h₀,h₁,fun t ht => ⟨(h t ht).1,hs (h t ht).2⟩⟩

theorem Runs.image {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Y : F → F} {f : E → F} {U : Set F} (h : Runs X D x y)
    (hmap : MapsTo f D U) (hd : ∀ z ∈ D, ∃ L : E →L[ℝ] F, HasFDerivAt f L z ∧ L (X z) = Y (f z)) :
    Runs Y U (f x) (f y) := by
  obtain ⟨T,γ,ht,h₀,h₁,h⟩ := h
  refine ⟨T,f ∘ γ,ht,congrArg _ h₀,congrArg _ h₁,fun t ht => ?_⟩
  obtain ⟨hγ,hm⟩ := h t ht
  obtain ⟨L,hL,he⟩ := hd _ hm
  exact ⟨(hL.comp_hasDerivAt t hγ).congr_deriv he,hmap hm⟩

theorem Runs.reverse (h : Runs X D x y) : Runs (-X) D y x := by
  obtain ⟨T,γ,ht,h₀,h₁,h⟩ := h
  refine ⟨T,fun t => γ (T-t),ht,by simp [h₁],by simp [h₀],fun t hmem => ?_⟩
  obtain ⟨hd,hm⟩ := h (T-t) ⟨sub_nonneg.mpr hmem.2,sub_le_self _ hmem.1⟩
  refine ⟨?_,hm⟩
  simpa [comp_def] using hd.scomp t ((hasDerivAt_id' t).const_sub T)

end Dulac.Surface
