module

public import Dulac.ReturnMap.PairLetter

@[expose] public section

/-! # Inverting continuous increasing germs at the right endpoint -/

namespace Dulac.ReturnMap

open Set Filter Function
open scoped Topology

noncomputable section
variable {f : Map}

theorem IncreasingGerm.hasInverse (h : IncreasingGerm f) (hc : ∀ᶠ t in right, ContinuousAt f t) :
    ∃ g : Map, IncreasingGerm g ∧ (∀ᶠ s in right, f (g s) = s) ∧ ∀ᶠ t in right, g (f t) = t := by
  obtain ⟨U,hU,hi⟩ := h.increasing
  have hall : ∀ᶠ t in right, t ∈ U ∧ ContinuousAt f t ∧ 0 < f t :=
    inter_mem hU (hc.and (h.tends.eventually eventually_mem_nhdsWithin))
  obtain ⟨b,hb,he⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp hall
  have hs : StrictMonoOn f (Ioo 0 b) := hi.mono (fun _ ht => (he ht).1)
  let g (s : ℝ) := Classical.epsilon (fun t => t ∈ Ioo 0 b ∧ f t = s)
  have hex {d : ℝ} (hd : d ∈ Ioo 0 b) {s : ℝ} (ht : s ∈ Ioo 0 (f d)) :
      g s ∈ Ioo 0 d ∧ f (g s) = s := by
    have ha : ∀ᶠ a in right, a ∈ Ioo 0 d ∧ f a < s :=
      inter_mem (Ioo_mem_nhdsGT hd.1) (h.tends (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.1)))
    obtain ⟨a,ha,hf⟩ := ha.exists
    have hj : Icc a d ⊆ Ioo 0 b := fun _ hz => ⟨ha.1.trans_le hz.1,hz.2.trans_lt hd.2⟩
    obtain ⟨u,hu,heq⟩ := intermediate_value_Icc ha.2.le
      (fun _ hx => (he (hj hx)).2.1.continuousWithinAt) ⟨hf.le,ht.2.le⟩
    have hg : g s ∈ Ioo 0 b ∧ f (g s) = s := Classical.epsilon_spec
      (p := fun t => t ∈ Ioo 0 b ∧ f t = s) ⟨u,hj hu,heq⟩
    exact ⟨⟨hg.1.1,(hs.lt_iff_lt hg.1 hd).mp (hg.2.trans_lt ht.2)⟩,hg.2⟩
  have ht : Tendsto g right right := by
    refine (nhdsGT_basis (0:ℝ)).tendsto_right_iff.mpr fun d hd => ?_
    obtain ⟨a,ha,had⟩ := exists_between (lt_min hd hb)
    have hA : a ∈ Ioo 0 b := ⟨ha,had.trans_le (min_le_right _ _)⟩
    filter_upwards [Ioo_mem_nhdsGT (he hA).2.2] with t ht
    have hi := (hex hA ht).1
    exact ⟨hi.1,hi.2.trans (had.trans_le (min_le_left _ _))⟩
  obtain ⟨d,hd,hdb⟩ := exists_between hb
  have hg : ∀ᶠ s in right, g s ∈ Ioo 0 b ∧ f (g s) = s := by
    filter_upwards [Ioo_mem_nhdsGT (he ⟨hd,hdb⟩).2.2] with t ht
    obtain ⟨⟨h₁,h₂⟩,he⟩ := hex ⟨hd,hdb⟩ ht
    exact ⟨⟨h₁,h₂.trans hdb⟩,he⟩
  refine ⟨g,⟨ht,_,hg,fun _ hx _ hy hxy => (hs.lt_iff_lt hx.1 hy.1).mp ?_⟩,
    hg.mono fun _ hh => hh.2,?_⟩
  · exact hx.2.trans_lt (hxy.trans_eq hy.2.symm)
  · filter_upwards [Ioo_mem_nhdsGT hb,h.tends.eventually hg] with t ht hh
    exact hs.injOn hh.1 ht hh.2

theorem Paired.letters (Q : Paired f) (hi : IncreasingGerm f) (hc : ∀ᶠ t in right, ContinuousAt f t) :
    ∃ l m : Letter, l.map = f ∧ Admissible l ∧ Admissible m ∧ ∀ᶠ t in right, m.map (l.map t) = t := by
  obtain ⟨g,hg,he,he'⟩ := hi.hasInverse hc
  exact ⟨Q.letter hi,(Q.letter hi).inverse hg he,rfl,Q.admissible hi,Q.admissible_inverse hi hg he,he'⟩

end
end Dulac.ReturnMap
