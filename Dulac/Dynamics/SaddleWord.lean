module

public import Dulac.Dynamics.SaddlePassage
public import Dulac.Dynamics.WordMarking
public import Dulac.Saddle.Alphabet
public import Dulac.Saddle.Noncrossing

@[expose] public section

/-!
# Passage words at a hyperbolic saddle

The input is the scalar first-exit germ on a chart square.
Regular continuation of both sections reduces arbitrary
positive marked passages to this germ.
-/

namespace Dulac.Saddle

open Set Function Filter Surface ReturnMap
open scoped Topology

variable {X : Plane → Plane} {ρ : ℝ} {U : Set Plane}

/-- Power and logarithmic-parameter representation of the
adapted first-exit germ at the specified characteristic ratio. -/
def Coordinates.Power (C : Coordinates X 0 ρ U) : Prop :=
  ∃ f, Nonempty (PowerLog f) ∧ ∀ᶠ s in ReturnMap.right, C.Passes s (f s)

/-- One square suffices for all four saddle sectors. -/
def Powers (ρ : ℝ) : Prop :=
  ∀ {X : Plane → Plane} {a b : ℝ}, Diagonal X a b → ρ = b/a →
    ∀ {U : Set Plane}, U ∈ 𝓝 0 → ∃ C : Coordinates X 0 ρ U,
      ∀ (c d : ℝ) (hc : c^2 = 1) (hd : d^2 = 1), (C.reflect c d hc hd).Power

theorem powers_of_irrational (hρ : Irrational ρ) : Powers ρ := by
  intro X a b h he U hU
  obtain ⟨R,hR,hC⟩ := h.coordinates he hU
  obtain ⟨C,_⟩ := hC (R/2) (by positivity) (by linarith)
  refine ⟨C,fun c d hc hd => ?_⟩
  obtain ⟨f,g,_,hf⟩ := (C.reflect c d hc hd).irrational_letter hρ
  exact ⟨f,⟨g⟩,hf⟩

namespace Coordinates

variable (C : Coordinates X 0 ρ U)

theorem described {k : NNReal} (hl : LipschitzOnWith k X U) (h : C.Power) :
    Described C.Passes := by
  obtain ⟨f,⟨P⟩,he⟩ := h
  have ht := P.lead.mul ((rpow_right P.rpos).mono_right nhdsWithin_le_nhds)
  rw [mul_zero] at ht
  have ht' : Tendsto f ReturnMap.right (𝓝 0) := ht.congr' (by
    filter_upwards [self_mem_nhdsWithin] with t hp
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hp _).ne')
  have hf := C.increasing hl he ht'
  refine ⟨[P.letter hf],by simpa using P.admissible hf,?_⟩
  filter_upwards [tendsto_fst.eventually he] with st he' hp
  exact C.unique hl he' hp

theorem entry_positive {s y : ℝ} (hp : C.Passes s y) : 0 < s := by
  obtain ⟨T,hT,γ,_,_,h,_,h₀,_,_⟩ := hp
  have he := (h 0 ⟨le_rfl,hT.le⟩).2.2.1
  rwa [h₀] at he

theorem sector_word (h : Described C.Passes) (hX : AnalyticOnNhd ℝ X U)
    {σ τ : ℝ → Plane} (hσ : TransverseArc X σ) (hτ : TransverseArc X τ)
    {u v : ℝ} (hu : u ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1)
    (he : σ 0 = C.lift (0,u)) (he' : τ 0 = C.lift (v,0)) :
    PassageWord X C.zone σ τ := by
  obtain ⟨f,hf,hf₀,hdf,hpre⟩ := C.entry_transition hX hσ hu he
  obtain ⟨g,hg,hg₀,hdg,hpost⟩ := C.exit_transition hX hτ hv he'
  have hf' : MarkChange f := ⟨hf,hf₀,hdf⟩
  have hg' : MarkChange g := ⟨hg,hg₀,hdg⟩
  change Described (fun s t => Runs X C.zone (σ s) (τ t))
  apply h.transfer hf' hg'
  filter_upwards [tendsto_fst.eventually (hpre.filter_mono nhdsWithin_le_nhds),
    tendsto_snd.eventually (hpost.filter_mono nhdsWithin_le_nhds),
    tendsto_fst.eventually hf'.small,tendsto_snd.eventually hg'.small] with st h₁ h₂ h₃ h₄ hrun
  have hp := C.passes_of_runs h₃.1 h₄.1 h₃.2 h₄.2 ((h₁.trans hrun).trans h₂)
  exact ⟨C.entry_positive hp,C.positive hp,hp⟩

private theorem axis_sign (u : ℝ) : ∃ b : ℝ, b^2 = 1 ∧ b*|u| = u := by
  rcases le_total 0 u with hp | hn
  · exact ⟨1,by norm_num,by simp [abs_of_nonneg hp]⟩
  · exact ⟨-1,by norm_num,by simp [abs_of_nonpos hn]⟩

theorem localWords {k : NNReal} (hl : LipschitzOnWith k X U)
    (h : ∀ (c d : ℝ) (hc : c^2 = 1) (hd : d^2 = 1), (C.reflect c d hc hd).Power)
    (hX : AnalyticOnNhd ℝ X U) (h₀ : X 0 = 0) : LocalWords X := by
  let I := {x | ∃ u : ℝ, u ≠ 0 ∧ |u| < 1 ∧ x = C.lift (0,u)}
  let O := {x | ∃ u : ℝ, u ≠ 0 ∧ |u| < 1 ∧ x = C.lift (u,0)}
  have hsmall {l : Filter ℝ} {γ : ℝ → Plane} (ha : Approaches X l γ) :
      ∀ᶠ t in l, C.lift (C.coord (γ t)) = γ t ∧ C.coord (γ t) ≠ 0 ∧
        |(C.coord (γ t)).1| < 1 ∧ |(C.coord (γ t)).2| < 1 := by
    have ht := C.tendsto_coord.comp ha.1
    filter_upwards [ha.2,ha.1.eventually C.left, ht (Metric.ball_mem_nhds 0 zero_lt_one)] with t hn he hm
    refine ⟨he,fun h => hn.2 ?_,?_⟩
    · rw [← he,h,C.origin,h₀]
    · simpa [Metric.mem_ball,Prod.norm_def,Real.norm_eq_abs] using hm
  refine ⟨C.zone,C.zone_mem,I,O,?_,?_,?_⟩
  · intro γ ha
    have he := C.incoming_tail (k := fun _ => 1) ha.1
      (ha.2.mono fun _ h => by simpa using h.1) (Eventually.of_forall fun _ => zero_le_one)
    filter_upwards [he,hsmall ha] with t he ht
    exact ⟨_,fun h => ht.2.1 (Prod.ext he h),ht.2.2.2,
      ht.1.symm.trans (congrArg C.lift (Prod.ext he rfl))⟩
  · intro γ ha
    have hd : ∀ᶠ t in atTop, HasDerivAt (fun s => γ (-s)) ((-1:ℝ) • X (γ (-t))) t := by
      filter_upwards [tendsto_neg_atTop_atBot.eventually ha.2] with t ht
      exact ht.1.scomp t (hasDerivAt_neg' t)
    have he := C.outgoing_tail (ha.1.comp tendsto_neg_atTop_atBot) hd
      (Eventually.of_forall fun _ => neg_nonpos.mpr zero_le_one)
    filter_upwards [tendsto_neg_atBot_atTop.eventually he,hsmall ha] with t he ht
    have he' : (C.coord (γ t)).2 = 0 := by simpa using he
    exact ⟨_,fun h => ht.2.1 (Prod.ext h he'),ht.2.2.1,
      ht.1.symm.trans (congrArg C.lift (Prod.ext rfl he'))⟩
  intro σ τ hσ hτ ⟨u,hu,hu',he⟩ ⟨v,hv,hv',he'⟩
  obtain ⟨a,ha,hav⟩ := axis_sign v
  obtain ⟨b,hb,hbu⟩ := axis_sign u
  let D := C.reflect a b ha hb
  rw [← C.zone_reflect a b ha hb]
  refine D.sector_word (D.described hl (h a b ha hb)) hX hσ hτ ⟨abs_pos.mpr hu,hu'⟩ ⟨abs_pos.mpr hv,hv'⟩ ?_ ?_
  · change σ 0 = C.lift (a*0,b*|u|)
    rwa [hbu,mul_zero]
  · change τ 0 = C.lift (a*|v|,b*0)
    rwa [hav,mul_zero]

end Coordinates

theorem Diagonal.localWords {a b : ℝ} (h : Diagonal X a b) (hp : Powers (b/a)) : LocalWords X := by
  obtain ⟨k,U,hU,hl⟩ := (h.analytic.contDiffAt (n := 1)).exists_lipschitzOnWith
  obtain ⟨C,hC⟩ := hp h rfl (inter_mem hU h.analytic.eventually_analyticAt)
  exact C.localWords (hl.mono inter_subset_left) hC (fun _ h => h.2) h.zero

end Dulac.Saddle
