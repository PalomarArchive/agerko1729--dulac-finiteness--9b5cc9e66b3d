module

public import Dulac.Dynamics.NodeMarking

@[expose] public section

/-! # Passage in both time directions through an oriented sector -/

namespace Dulac.SaddleNode.Window

open Set Function Filter Surface ReturnMap
open scoped Topology

variable {X : Plane → Plane} {w B : Plane → ℝ} {k : ℕ} {P : Polynomial ℝ}
  {S : Passage k P B} (V : Window X w S)

theorem sector {σ τ : ℝ → Plane} (hs : TransverseArc X σ) (ht : TransverseArc X τ)
    (h₀ : σ 0 ∈ V.U) (h₁ : τ 0 ∈ V.U) (hx : (σ 0).1 = 0) (hy : 0 < (σ 0).2)
    (hd : 0 < (τ 0).1) (hz : S.I (τ 0) = 0) (hn : P.eval 0 ≠ 0) :
    TwoWays X V.U σ τ := by
  obtain ⟨c,hc,f,hf,hpre⟩ := V.entry hs h₀ hx hy hn
  obtain ⟨d,hd,y,hy,hz,g,hg,hpost⟩ := V.exit ht h₁ hd hz
  obtain ⟨l,m,hl,hm,hinv,hmap⟩ := S.marking c hc d hd y hy hz
  have hcond : ∀ᶠ st in right ×ˢ right, Runs X V.U (σ st.1) (τ st.2) →
      0 < f st.1 ∧ 0 < g st.2 ∧ l.map (f st.1) = g st.2 := by
    have hlim : Tendsto f right (𝓝 0) := by
      simpa only [hf.zero] using hf.analytic.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    have he := hlim.eventually (eventually_nhdsWithin_iff.mp
      (hmap.and (l.inc.tends.eventually self_mem_nhdsWithin)))
    filter_upwards [tendsto_fst.eventually he,tendsto_fst.eventually (hpre.filter_mono nhdsWithin_le_nhds),
      tendsto_snd.eventually (hpost.filter_mono nhdsWithin_le_nhds)] with st he h₁ h₂ hr
    have hrun := (h₁.trans hr).trans h₂
    obtain ⟨hp,heq⟩ := V.integral_runs hrun hd.1
    have h := he hp.1.1
    have h' := h.1 (y+g st.2) (V.bounds _ hrun.stop).2 heq
    have he' := add_left_cancel h'
    exact ⟨hp.1.1,he'.symm ▸ h.2,he'.symm⟩
  have hfor : Described (fun s t => l.map s = t) :=
    ⟨[l],by simpa using hl,Eventually.of_forall fun _ h => h⟩
  have hback : Described (fun t s => l.map s = t) := by
    refine ⟨[m],by simpa using hm,?_⟩
    filter_upwards [tendsto_snd.eventually hinv] with st he he'
    exact (congrArg m.map he'.symm).trans he
  refine ⟨hfor.transfer hf hg hcond,hback.transfer hg hf ?_⟩
  filter_upwards [(tendsto_snd.prodMk tendsto_fst).eventually hcond] with st he h
  have h' := he h
  exact ⟨h'.2.1,h'.1,h'.2.2⟩

end Dulac.SaddleNode.Window
