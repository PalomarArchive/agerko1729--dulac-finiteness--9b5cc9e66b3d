module

public import Dulac.Dynamics.DiagonalWords
public import Dulac.Dynamics.WordMarking
public import Dulac.Saddle.Change

@[expose] public section

/-!
# Transport of local words

A local analytic chart carries solution tails, constrained passages,
and transverse section parameters to the pushed field. Passing to
the negative field reverses the order of the sections.
-/

namespace Dulac.Surface

open Set Function Filter Saddle ReturnMap
open scoped Topology

variable {X : Plane → Plane}

theorem LocalWords.of_change (C : Change) (h : LocalWords (C.push X)) : LocalWords X := by
  obtain ⟨W,hW,I,O,hI,hO,hw⟩ := h
  let V := {p | C.f p ∈ W ∧ AnalyticAt ℝ C.f p ∧ Injective (fderiv ℝ C.f p) ∧
    fderiv ℝ C.f p (X p) = C.push X (C.f p)}
  have hV : V ∈ 𝓝 0 := by
    have hleft : C.g ∘ C.f =ᶠ[𝓝 0] id := C.left
    filter_upwards [C.tendsto hW,C.analytic.eventually_analyticAt,
      C.tendsto.eventually C.analytic_inv.eventually_analyticAt,
      hleft.eventuallyEq_nhds,C.push_eq X] with p hp hf hg he heq
    refine ⟨hp,hf,?_,heq⟩
    have hh := he.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ hg.differentiableAt hf.differentiableAt,fderiv_id] at hh
    apply LeftInverse.injective (g := fderiv ℝ C.g (C.f p))
    exact fun u => congrArg (fun A : Plane →L[ℝ] Plane => A u) hh
  have htail {l : Filter ℝ} {γ : ℝ → Plane} (h : Approaches X l γ) :
      Approaches (C.push X) l (C.f ∘ γ) := by
    refine ⟨C.tendsto.comp h.1,?_⟩
    filter_upwards [h.2,h.1 hV] with t ht hv
    simp only [comp_apply,← hv.2.2.2]
    exact ⟨hv.2.1.differentiableAt.hasFDerivAt.comp_hasDerivAt t ht.1,
      fun he => ht.2 (hv.2.2.1 (he.trans (map_zero _).symm))⟩
  have harc {σ : ℝ → Plane} (hσ : TransverseArc X σ) (hm : σ 0 ∈ V) :
      TransverseArc (C.push X) (C.f ∘ σ) := by
    refine ⟨hm.2.1.comp hσ.1,?_⟩
    rw [(hm.2.1.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hσ.1.differentiableAt.hasDerivAt).deriv]
    simp only [comp_apply,← hm.2.2.2]
    exact (independent_det _ _).mp (((independent_det _ _).mpr hσ.2).map _ hm.2.2.1)
  refine ⟨V,hV,V ∩ C.f ⁻¹' I,V ∩ C.f ⁻¹' O,
    fun _ h => (h.1.eventually hV).and (hI _ (htail h)),
    fun _ h => (h.1.eventually hV).and (hO _ (htail h)),?_⟩
  intro σ τ hs ht hi ho
  obtain ⟨w,ha,he⟩ := hw _ _ (harc hs hi.1) (harc ht ho.1) hi.2 ho.2
  refine ⟨w,ha,?_⟩
  filter_upwards [he] with st he' hr
  exact he' (hr.image (f := C.f) (fun _ h => h.1)
    (fun _ h => ⟨_,h.2.1.differentiableAt.hasFDerivAt,h.2.2.2⟩))

theorem TransverseArc.neg {σ : ℝ → Plane} (h : TransverseArc X σ) : TransverseArc (-X) σ :=
  ⟨h.1,by simpa [det,sub_eq_add_neg,add_comm] using neg_ne_zero.mpr h.2⟩

theorem Approaches.reverse {l l' : Filter ℝ} {γ : ℝ → Plane} (h : Approaches X l γ)
    (ht : Tendsto (fun t : ℝ => -t) l' l) : Approaches (-X) l' (fun t => γ (-t)) := by
  refine ⟨h.1.comp ht,?_⟩
  filter_upwards [ht.eventually h.2] with t h
  exact ⟨by simpa [comp_def] using h.1.scomp t (hasDerivAt_neg' t),neg_ne_zero.mpr h.2⟩

/-- Forward and backward descriptions of a single confined relation. -/
def TwoWays (X : Plane → Plane) (W : Set Plane) (σ τ : ℝ → Plane) : Prop :=
  Described (fun s t => Runs X W (σ s) (τ t)) ∧ Described (fun t s => Runs X W (σ s) (τ t))

theorem TwoWays.localWords {I O W : Set Plane} (hW : W ∈ 𝓝 0)
    (hI : ∀ γ, Approaches X atTop γ → ∀ᶠ t in atTop, γ t ∈ I)
    (hO : ∀ γ, Approaches X atBot γ → ∀ᶠ t in atBot, γ t ∈ O)
    (hpass : ∀ σ τ, TransverseArc X σ → TransverseArc X τ → σ 0 ∈ I → τ 0 ∈ O → TwoWays X W σ τ) :
    LocalWords X ∧ LocalWords (-X) := by
  refine ⟨⟨W,hW,I,O,hI,hO,fun σ τ hs ht hi ho => (hpass σ τ hs ht hi ho).1⟩,
    W,hW,O,I,?_,?_,?_⟩
  · intro γ h
    have hh := h.reverse tendsto_neg_atBot_atTop
    rw [neg_neg] at hh
    simpa using tendsto_neg_atTop_atBot.eventually (hO _ hh)
  · intro γ h
    have hh := h.reverse tendsto_neg_atTop_atBot
    rw [neg_neg] at hh
    simpa using tendsto_neg_atBot_atTop.eventually (hI _ hh)
  intro τ σ ht hs ho hi
  obtain ⟨w,ha,he⟩ := (hpass σ τ (by simpa using hs.neg) (by simpa using ht.neg) hi ho).2
  refine ⟨w,ha,?_⟩
  filter_upwards [he] with st he' hr
  exact he' (by simpa using hr.reverse)

theorem Described.mono {P Q : ℝ → ℝ → Prop} (h : Described P)
    (hm : ∀ᶠ st in right ×ˢ right, Q st.1 st.2 → P st.1 st.2) : Described Q := by
  obtain ⟨w,ha,he⟩ := h
  refine ⟨w,ha,?_⟩
  filter_upwards [he,hm] with _ he' hm' hq
  exact he' (hm' hq)

theorem TwoWays.mono {Y : Plane → Plane} {U W : Set Plane} {σ τ η ζ : ℝ → Plane}
    (h : TwoWays Y U η ζ)
    (hm : ∀ᶠ st in right ×ˢ right, Runs X W (σ st.1) (τ st.2) → Runs Y U (η st.1) (ζ st.2)) :
    TwoWays X W σ τ :=
  ⟨h.1.mono hm,h.2.mono ((tendsto_snd.prodMk tendsto_fst).eventually hm)⟩

end Dulac.Surface
