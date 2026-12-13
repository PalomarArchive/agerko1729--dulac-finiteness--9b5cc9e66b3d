module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section

/-!
# Identity or strict sign (§6.4) and the endpoint contradiction (§8.5)

Only values on some positive interval matter. A representative may take
arbitrary values at zero and outside its germ's domain.
-/

namespace Dulac.ReturnMap

open Function Filter Set
open scoped Topology

abbrev right : Filter ℝ := 𝓝[>] 0

def Trichotomy (W : ℝ → ℝ) : Prop :=
  (∀ᶠ x in right, W x = x) ∨ (∀ᶠ x in right, x < W x) ∨ (∀ᶠ x in right, W x < x)

def IsolatedFixed (W : ℝ → ℝ) (x : ℝ) : Prop :=
  W x = x ∧ ∀ᶠ z in 𝓝 x, W z = z → z = x

variable {W V : ℝ → ℝ}

theorem Trichotomy.congr (h : Trichotomy W) (he : W =ᶠ[right] V) : Trichotomy V := by
  rcases h with h | h | h
  · exact .inl (he.symm.trans h)
  · exact .inr (.inl ((he.and h).mono (fun _ hh => hh.1 ▸ hh.2)))
  · exact .inr (.inr ((he.and h).mono (fun _ hh => hh.1 ▸ hh.2)))

theorem Trichotomy.no_isolated_fixed (h : Trichotomy W) :
    ∀ᶠ x in right, ¬ IsolatedFixed W x := by
  rcases h with he | hp | hn
  · obtain ⟨b, hb, he⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp he
    refine (nhdsGT_basis (0 : ℝ)).eventually_iff.mpr ⟨b, hb, ?_⟩
    intro x hx ⟨_, hi⟩
    have hm : ∀ᶠ z in 𝓝[>] x, z ∈ Ioo 0 b := mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx)
    have ho : ∀ᶠ z in 𝓝[>] x, x < z := self_mem_nhdsWithin
    obtain ⟨z, hz, hz', huniq⟩ := (hm.and (ho.and (hi.filter_mono nhdsWithin_le_nhds))).exists
    exact hz'.ne' (huniq (he hz))
  · exact hp.mono (fun _ hx hi => hx.ne' hi.1)
  · exact hn.mono (fun _ hx hi => hx.ne hi.1)

theorem Trichotomy.not_accumulating (h : Trichotomy W) {s : ℕ → ℝ}
    (ht : Tendsto s atTop right) (hi : ∀ n, IsolatedFixed W (s n)) : False := by
  obtain ⟨n, hn⟩ := (ht.eventually h.no_isolated_fixed).exists
  exact hn (hi n)

/-- Regular analytic return germs need no winding-domain estimates. -/
theorem analytic_trichotomy (h : AnalyticAt ℝ W 0) : Trichotomy W := by
  rcases h.eventually_eq_or_eventually_ne analyticAt_id with hz | hn
  · exact .inl (hz.filter_mono nhdsWithin_le_nhds)
  have hn' : ∀ᶠ x in right, W x ≠ x :=
    hn.filter_mono (nhdsWithin_mono _ (fun _ hx => ne_of_gt hx))
  have hc : ∀ᶠ x in right, ContinuousAt W x :=
    (h.eventually_analyticAt.mono (fun _ hx => hx.continuousAt)).filter_mono nhdsWithin_le_nhds
  obtain ⟨b, hb, hu⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp (hn'.and hc)
  let d := fun x => W x - x
  have hd : ContinuousOn d (Ioo 0 b) := fun x hx =>
    ((hu hx).2.sub continuousAt_id).continuousWithinAt
  have hm : d '' Ioo 0 b ⊆ Ioi 0 ∪ Iio 0 := by
    rintro _ ⟨x, hx, rfl⟩
    exact (lt_or_gt_of_ne (sub_ne_zero.mpr (hu hx).1)).symm
  have disj : Disjoint (Ioi (0 : ℝ)) (Iio 0) := 
    disjoint_left.mpr fun x hp hn => lt_asymm (show 0 < x from hp) hn
  rcases (isPreconnected_Ioo.image d hd).subset_or_subset isOpen_Ioi isOpen_Iio disj hm with hp | hn
  · exact .inr (.inl ((nhdsGT_basis (0 : ℝ)).eventually_iff.mpr
      ⟨b, hb, fun _ hx => sub_pos.mp (hp ⟨_, hx, rfl⟩)⟩))
  · exact .inr (.inr ((nhdsGT_basis (0 : ℝ)).eventually_iff.mpr
      ⟨b, hb, fun _ hx => sub_neg.mp (hn ⟨_, hx, rfl⟩)⟩))

/-- The positive endpoint and strict order properties of the letters.
Only these properties are needed to transfer the sign back after a cyclic cut. -/
structure IncreasingGerm (f : ℝ → ℝ) : Prop where
  tends : Tendsto f right right
  increasing : ∃ U ∈ right, StrictMonoOn f U

theorem IncreasingGerm.id : IncreasingGerm id :=
  ⟨tendsto_id, univ, univ_mem, strictMono_id.strictMonoOn _⟩

theorem IncreasingGerm.comp (h : IncreasingGerm W) (k : IncreasingGerm V) :
    IncreasingGerm (W ∘ V) := by
  obtain ⟨U, hU, hu⟩ := h.increasing
  obtain ⟨S, hS, hs⟩ := k.increasing
  exact ⟨h.tends.comp k.tends, S ∩ V ⁻¹' U, inter_mem hS (k.tends hU),
    fun _ hx _ hy hxy => hu hx.2 hy.2 (hs hx.1 hy.1 hxy)⟩

theorem IncreasingGerm.unrotate (h : IncreasingGerm W) (k : IncreasingGerm V)
    (hs : Trichotomy (W ∘ V)) : Trichotomy (V ∘ W) := by
  obtain ⟨U, hU, hi⟩ := h.increasing
  have hboth : ∀ᶠ x in right, x ∈ U ∧ V (W x) ∈ U :=
    inter_mem hU ((k.tends.comp h.tends) hU)
  rcases hs with he | hp | hn
  · left
    filter_upwards [hboth, h.tends.eventually he] with x hx he
    exact hi.injOn hx.2 hx.1 he
  · right; left
    filter_upwards [hboth, h.tends.eventually hp] with x hx hp
    exact (hi.lt_iff_lt hx.1 hx.2).mp hp
  · right; right
    filter_upwards [hboth, h.tends.eventually hn] with x hx hn
    exact (hi.lt_iff_lt hx.2 hx.1).mp hn

end Dulac.ReturnMap
