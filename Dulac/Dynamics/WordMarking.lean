module

public import Dulac.Dynamics.ReturnSlope

@[expose] public section

/-!
# Changing the marking of a passage

If a transverse marking has negative slope then its positive
half cannot enter the specified positive sector. Otherwise the
marking and its local inverse belong to the regular alphabet.
-/

namespace Dulac.Surface

open Set Function Filter ReturnMap
open scoped Topology

variable {f g : ℝ → ℝ}

structure MarkChange (f : ℝ → ℝ) : Prop where
  analytic : AnalyticAt ℝ f 0
  zero : f 0 = 0
  slope : deriv f 0 ≠ 0

namespace MarkChange

theorem slope_or_neg (h : MarkChange f) : 0 < deriv f 0 ∨ ∀ᶠ t in right, f t < 0 := by
  rcases h.slope.lt_or_gt with hn | hp
  · right
    have ht := h.analytic.differentiableAt.hasDerivAt.tendsto_slope.eventually_lt_const hn
    filter_upwards [ht.filter_mono (nhdsWithin_mono _ (fun _ ht => ne_of_gt ht)),
      self_mem_nhdsWithin] with t ht ht'
    exact h.zero ▸ (slope_neg_iff_of_le ht'.le).mp ht
  · exact Or.inl hp

theorem regular (h : MarkChange f) (hp : 0 < deriv f 0) : Regular f :=
  ⟨f,h.analytic,h.zero,hp,.rfl⟩

theorem small (h : MarkChange f) : ∀ᶠ s in right, |f s| < 1 ∧ f s ≠ 0 := by
  have ht : Tendsto f right (𝓝 0) := by
    simpa only [h.zero] using h.analytic.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have hne : ∀ᶠ s in right, f s ≠ 0 := by
    rcases h.slope_or_neg with hp | hn
    · exact ((h.regular hp).inc.tends.eventually self_mem_nhdsWithin).mono fun _ hx => hx.ne'
    · exact hn.mono fun _ hx => hx.ne
  filter_upwards [ht (Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one),hne] with s hs hn
  exact ⟨abs_lt.mpr hs,hn⟩

theorem inverse (h : MarkChange f) (hp : 0 < deriv f 0) :
    ∃ g, Regular g ∧ ∀ᶠ t in right, g (f t) = t := by
  let k := fun p : ℝ × ℝ => f p.2 - p.1
  have hk : AnalyticAt ℝ k (0,0) := (h.analytic.comp_of_eq analyticAt_snd rfl).sub analyticAt_fst
  have hd : deriv (fun t => k (0,t)) 0 ≠ 0 := by simpa [k] using h.slope
  obtain ⟨g,hg₀,hg,_,he⟩ := analytic_event hk hd
  have heq : g ∘ f =ᶠ[𝓝 0] id := by
    have ht : Tendsto (fun t => (f t,t)) (𝓝 0) (𝓝 (0,0)) := by
      simpa only [h.zero,id_eq] using (h.analytic.continuousAt.prodMk continuousAt_id).tendsto
    filter_upwards [ht.eventually he] with t ht
    exact ht.mp (by simp [k,h.zero])
  have hd' := (hg.differentiableAt.hasDerivAt.comp_of_eq 0 h.analytic.differentiableAt.hasDerivAt
    h.zero.symm).unique ((hasDerivAt_id _).congr_of_eventuallyEq heq)
  have hpos : 0 < deriv g 0 := pos_of_mul_pos_left (by rw [hd']; exact zero_lt_one) hp.le
  exact ⟨g,⟨g,hg,hg₀,hpos,.rfl⟩,heq.filter_mono nhdsWithin_le_nhds⟩

end MarkChange

/-- One-sided description of a binary relation by an admissible word. -/
def Described (R : ℝ → ℝ → Prop) : Prop :=
  ∃ w : Word, (∀ l ∈ w, Admissible l) ∧ ∀ᶠ st in right ×ˢ right, R st.1 st.2 → w.run st.1 = st.2

theorem Described.transfer {R Q : ℝ → ℝ → Prop} (h : Described R)
    (hf : MarkChange f) (hg : MarkChange g)
    (he : ∀ᶠ st in right ×ˢ right, Q st.1 st.2 → 0 < f st.1 ∧ 0 < g st.2 ∧ R (f st.1) (g st.2)) :
    Described Q := by
  rcases hf.slope_or_neg with hp | hn
  swap
  · refine ⟨[],by simp,?_⟩
    filter_upwards [he,tendsto_fst.eventually hn] with st hst hn hq
    exact (hn.not_gt (hst hq).1).elim
  rcases hg.slope_or_neg with hp' | hn
  swap
  · refine ⟨[],by simp,?_⟩
    filter_upwards [he,tendsto_snd.eventually hn] with st hst hn hq
    exact (hn.not_gt (hst hq).2.1).elim
  obtain ⟨w,hw,heq⟩ := h
  obtain ⟨k,hk,hinv⟩ := hg.inverse hp'
  have hreg := hf.regular hp
  have hreg' := hg.regular hp'
  refine ⟨[hreg.letter] ++ w ++ [hk.letter],?_,?_⟩
  · intro l hl
    simp only [List.mem_append,List.mem_singleton] at hl
    rcases hl with (rfl | hmem) | rfl
    · exact hreg.admissible
    · exact hw _ hmem
    · exact hk.admissible
  have ht : Tendsto (fun st : ℝ × ℝ => (f st.1,g st.2)) (right ×ˢ right) (right ×ˢ right) :=
    (hreg.inc.tends.comp tendsto_fst).prodMk (hreg'.inc.tends.comp tendsto_snd)
  filter_upwards [he,ht.eventually heq,tendsto_snd.eventually hinv] with st hst heq' hinv' hq
  rw [Word.run_append,Word.run_append]
  exact (congrArg k (heq' (hst hq).2.2)).trans hinv'

end Dulac.Surface
