module

public import Dulac.Dynamics.ChartPassage

@[expose] public section

/-!
# From a local passage identity to isolated physical returns

A planar germ need identify endpoints only for pairs connected
by actual trajectories in the chosen neighbourhood. Perturbing
each selected crossing in the physical chart supplies such pairs
in a neighbourhood of that crossing.
-/

namespace Dulac.Surface

open Set Function Filter TopologicalSpace ReturnMap
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {X : E → E} {D U : Set E} {p x y : E} {W : Set Plane} {B : Patch D p}
  {K : ℕ → NonemptyCompacts E}

private theorem local_product {P : ℝ × ℝ → Prop} (h : ∀ᶠ st in ReturnMap.right ×ˢ ReturnMap.right, P st) :
    ∀ᶠ st in ReturnMap.right ×ˢ ReturnMap.right, ∀ᶠ uv in 𝓝 st, P uv := by
  obtain ⟨S,hS,T,hT,h⟩ := mem_prod_iff.mp h
  obtain ⟨a,ha,ha'⟩ := (nhdsGT_basis (0:ℝ)).mem_iff.mp hS
  obtain ⟨b,hb,hb'⟩ := (nhdsGT_basis (0:ℝ)).mem_iff.mp hT
  filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT ha) (Ioo_mem_nhdsGT hb)] with st hs
  exact eventually_of_mem ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hs)
    fun uv hu => h ⟨ha' hu.1,hb' hu.2⟩

theorem Patch.Window.tracks (J : B.Window X W U) (hc : Continuous X)
    (A : Gate X D K x) (F : Gate X D K y) (ha : A.Oriented) (hb : F.Oriented)
    (hm : ∀ i, (K i : Set E) ⊆ D)
    (hrun : ∀ᶠ i in selected, Runs X ((K i : Set E) ∩ U) (A.point i) (F.point i))
    {f : Map} (hf : ∀ᶠ st in ReturnMap.right ×ˢ ReturnMap.right, Runs B.model W
      (B.coord (A.chart.arc st.1)) (B.coord (F.chart.arc st.2)) → f st.1 = st.2) :
    A.Tracks F f := by
  have hprod : Tendsto (fun i => (A.seq i,F.seq i)) selected (ReturnMap.right ×ˢ ReturnMap.right) := ha.tends.prodMk hb.tends
  have hs := (A.tends.mono_left selected_le)
  have ht := (F.converges.mono_left selected_le)
  have htr : ∀ᶠ y' in 𝓝 y, fderiv ℝ F.chart.height y' (X y') ≠ 0 :=
    (F.chart.height_an.fderiv.continuousAt.clm_apply hc.continuousAt).eventually_ne F.chart.tr
  filter_upwards [hrun, hprod.eventually (local_product hf),F.meets.filter_mono selected_le,
    hs.eventually A.chart.maps,hs.eventually A.chart.arc_an.eventually_analyticAt,
    ht.eventually F.chart.coord_an.eventually_analyticAt, ht.eventually F.chart.level.eventually_nhds,
    ht.eventually F.chart.height_an.eventually_analyticAt,ht.eventually htr]
    with i hrun' he hB hA hσ hcoord hlev hh htr'
  have hr := hrun'.mono (show (K i : Set E) ∩ U ⊆ (D ∩ U) ∩ (K i : Set E) from
    fun _ h => ⟨⟨hm i h.1,h.2⟩,h.1⟩)
  have hbase : f (A.seq i) = F.seq i := he.self_of_nhds (J.runs (hr.mono inter_subset_left))
  obtain ⟨k,hk,hk₀,hnear⟩ := J.perturb hσ hr hh htr'
  let v := F.chart.coord ∘ k
  have hv : AnalyticAt ℝ v (A.seq i) := hcoord.comp_of_eq hk hk₀
  have hv₀ : v (A.seq i) = F.seq i := (congrArg F.chart.coord hk₀).trans hB.2
  have ht' : Tendsto k (𝓝 (A.seq i)) (𝓝 (F.point i)) := hk₀ ▸ hk.continuousAt.tendsto
  have hp : Tendsto (fun z => (z,v z)) (𝓝 (A.seq i)) (𝓝 (A.seq i,F.seq i)) :=
    tendsto_id.prodMk_nhds (hv₀ ▸ hv.continuousAt.tendsto)
  have hall (V : Set E) (ho : IsOpen V) (hV : (K i : Set E) ⊆ V) :
      ∀ᶠ t in 𝓝 (A.seq i), f t = v t ∧ Runs X (D ∩ V) (A.chart.arc t) (F.chart.arc (f t)) := by
    filter_upwards [hnear V ho hV, hA.2.2 hr.start.1.1, ht'.eventually hlev, hp.eventually he]
      with t hnear' hD hl he'
    obtain ⟨hg,hp'⟩ := hnear' hD
    have hmem := hl (hg.trans (F.chart.on_level _ hB.1.2))
    have heq : F.chart.arc (v t) = k t := F.chart.covers _ hmem (subset_closure hp'.stop.1.1)
    have hval : f t = v t := by
      apply he'
      rw [heq]
      exact J.runs (hp'.mono inter_subset_left)
    refine ⟨hval,?_⟩
    rw [hval,heq]
    exact hp'.mono fun _ h => ⟨h.1.1,h.2⟩
  have hcong : f =ᶠ[𝓝 (A.seq i)] v := (hall univ isOpen_univ (subset_univ _)).mono fun _ h => h.1
  exact ⟨hbase,hv.continuousAt.congr_of_eventuallyEq hcong,
    fun V ho hV => (hall V ho hV).mono fun _ h => h.2⟩

end Dulac.Surface
