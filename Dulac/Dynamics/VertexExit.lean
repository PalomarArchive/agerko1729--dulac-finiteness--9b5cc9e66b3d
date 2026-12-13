module

public import Dulac.Dynamics.VertexGates

@[expose] public section

/-!
# First exit from a coordinate disc

The closed disc and its outward rim are compact in the phase
space. At a first exit from the open disc the local radial
velocity is nonnegative.
-/

namespace Dulac.Vertex.Discs

open Set Function Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : E → E} {C G : Set E} {B : ∀ p : Points X G, Chart X C p.val}
  {A : ∀ s : Edges X G, Route X G s} {r : ℝ} (h : Discs C B A r)
  (p : Points X G) {y : E}

def disk (_ : Discs C B A r) (p : Points X G) := {y ∈ C | (B p).scale y ≤ r}

def outerRim (_ : Discs C B A r) (p : Points X G) :=
  {y ∈ C | (B p).scale y = r ∧ 0 ≤ speed (B p) y}

theorem contains (hy : y ∈ h.disk p) : y ∈ C ∩ interior (B p).domain :=
  ⟨hy.1,(h.inside p _ hy.1 hy.2).1⟩

theorem scale_cont (hy : y ∈ h.disk p) : ContinuousAt (B p).scale y := by
  have hi := (h.contains p hy).2
  apply ((radius_continuous _).continuousAt.comp
    ((B p).continuousAt ⟨hy.1,interior_subset hi⟩)).congr_of_eventuallyEq
  exact eventually_of_mem (mem_interior_iff_mem_nhds.mp hi) fun _ hz => (B p).scale_of_mem hz

theorem speed_cont (hy : y ∈ h.disk p) : ContinuousAt (speed (B p)) y := by
  obtain ⟨hi,hreg⟩ := h.inside p _ hy.1 hy.2
  have hc := (B p).continuousAt ⟨hy.1,interior_subset hi⟩
  have hf := hreg.continuousAt.comp hc
  exact continuousAt_const.mul (((hc.fst.sub continuousAt_const).mul hf.fst).add
    ((hc.snd.sub continuousAt_const).mul hf.snd))

theorem compact_disk (hC : IsCompact C) : IsCompact (h.disk p) := by
  have heq : h.disk p = (C ∩ (B p).domain) ∩ (B p).scale ⁻¹' Iic r := by
    ext z
    exact ⟨fun hm => ⟨⟨hm.1,interior_subset (h.contains p hm).2⟩,hm.2⟩,fun hm => ⟨hm.1.1,hm.2⟩⟩
  have hc : ContinuousOn (B p).scale (C ∩ (B p).domain) := by
    apply ContinuousOn.congr
      ((radius_continuous _).comp_continuousOn (show ContinuousOn (B p).coord _ from
        fun _ hy => ((B p).continuousAt hy).continuousWithinAt))
    exact fun _ hy => (B p).scale_of_mem hy.2
  rw [heq]
  have hk := hC.inter_right (B p).closed
  exact hk.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hk.isClosed isClosed_Iic)
    inter_subset_left

theorem compact_rim (hC : IsCompact C) : IsCompact (h.outerRim p) := by
  let k := fun y => ((B p).scale y,speed (B p) y)
  have hc : ContinuousOn k (h.disk p) :=
    fun y hy => ((h.scale_cont p hy).prodMk (h.speed_cont p hy)).continuousWithinAt
  have heq : h.outerRim p = h.disk p ∩ k ⁻¹' ({r} ×ˢ Ici 0) := by
    ext z
    exact ⟨fun hm => ⟨⟨hm.1,hm.2.1.le⟩,hm.2⟩,fun hm => ⟨hm.1.1,hm.2⟩⟩
  rw [heq]
  have hk := h.compact_disk p hC
  exact hk.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed hk.isClosed (isClosed_singleton.prod isClosed_Ici))
    inter_subset_left

theorem first_exit (hC : IsCompact C) {γ : ℝ → E}
    (hd : ∀ t, HasDerivAt γ (X (γ t)) t) (hm : ∀ t, γ t ∈ C)
    (h₀ : (B p).scale (γ 0) < r) {b : ℝ} (hb : 0 ≤ b) (he : r ≤ (B p).scale (γ b)) :
    ∃ t > (0:ℝ), γ t ∈ h.outerRim p ∧ ∀ u ∈ Icc 0 t, γ u ∈ h.disk p := by
  let V := interior ((B p).scale ⁻¹' Iio r)
  have hin (t : ℝ) : γ t ∈ V ↔ (B p).scale (γ t) < r :=
    ⟨fun hmem => show γ t ∈ (B p).scale ⁻¹' Iio r from interior_subset hmem,
      fun ht => mem_interior_iff_mem_nhds.mpr
        (h.scale_cont p ⟨hm t,ht.le⟩ (Iio_mem_nhds ht))⟩
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hk : IsCompact (Icc 0 b ∩ γ ⁻¹' Vᶜ) := isCompact_Icc.inter_right
    (isOpen_interior.isClosed_compl.preimage hc)
  obtain ⟨t,⟨ht,hout⟩,hmin⟩ := hk.exists_isLeast
    ⟨b,right_mem_Icc.mpr hb,fun hmem => he.not_gt ((hin b).mp hmem)⟩
  have ht' : 0 < t := ht.1.lt_of_ne (fun heq => hout (heq ▸ (hin 0).mpr h₀))
  have hbefore (u : ℝ) (hu : u ∈ Ico 0 t) : (B p).scale (γ u) < r := by
    apply (hin _).mp
    by_contra hn
    exact hu.2.not_ge (hmin ⟨⟨hu.1,hu.2.le.trans ht.2⟩,hn⟩)
  have hend : γ t ∈ h.disk p := by
    apply (h.compact_disk p hC).isClosed.mem_of_tendsto
      ((hc.tendsto t).mono_left (nhdsWithin_le_nhds (s := Iio t)))
    filter_upwards [Ioo_mem_nhdsLT ht'] with u hu
    exact ⟨hm u,(hbefore u ⟨hu.1.le,hu.2⟩).le⟩
  have heq : (B p).scale (γ t) = r := le_antisymm hend.2
    (le_of_not_gt fun hlt => hout ((hin _).mpr hlt))
  have hder : HasDerivAt ((B p).scale ∘ γ) (speed (B p) (γ t)) t :=
    (B p).scale_deriv (h.contains p hend) (hd t)
  have hpos : 0 ≤ speed (B p) (γ t) := by
    by_contra! hn
    have he := hder.tendsto_slope.eventually_lt_const hn
    have he' : ∀ᶠ u in 𝓝[<] t, False := by
      filter_upwards [Ioo_mem_nhdsLT ht', (eventually_nhdsWithin_iff.mp he).filter_mono
        nhdsWithin_le_nhds] with u hu hh
      have hlt := (slope_neg_iff_of_le hu.2.le).mp (slope_comm ((B p).scale ∘ γ) t u ▸ hh hu.2.ne)
      exact (hbefore _ ⟨hu.1.le,hu.2⟩).not_ge (heq.symm.trans_le hlt.le)
    exact he'.exists.choose_spec
  refine ⟨t,ht',⟨hm t,heq,hpos⟩,fun u hu => ?_⟩
  rcases hu.2.lt_or_eq with hl | rfl
  · exact ⟨hm u,(hbefore u ⟨hu.1,hl⟩).le⟩
  · exact hend

end Dulac.Vertex.Discs
