module

public import Dulac.Scales.Bounded

@[expose] public section

/-! # Comparison on the whole space of represented germs (§6.2) -/

namespace Dulac.Scales

open Dulac.Algebra Dulac.ReturnMap Filter Function
open scoped Topology

noncomputable section

variable {G : Graph} {f g : Germ} {a b : Exponent G.n} {c : ℝ}

theorem Ratio.neg_left (h : Ratio f g c) : Ratio (-f) g (-c) := by
  simpa [Ratio,neg_div] using Tendsto.neg h

theorem finite_of_mag (hr : Ratio f (G.mag a b) c) (ho : toColex b ≤ toColex a) :
    ∃ k, Tendsto f right (𝓝 k) := by
  rcases ho.eq_or_lt with he | he
  · rw [toColex.injective he,Graph.mag_self] at hr
    exact ⟨c,by simpa [Ratio] using hr⟩
  · exact ⟨_,hr.limit (G.mag_zero _ _ he) (.of_forall fun _ => (G.mag_pos _ _ _).ne')⟩

theorem Rep.classify (h : Rep G f) :
    (∃ c, Tendsto f right (𝓝 c)) ∨ Diverges f ∨ Diverges (-f) := by
  by_cases hf : f =ᶠ[right] 0
  · exact .inl ⟨0,tendsto_const_nhds.congr' hf.symm⟩
  obtain ⟨a,b,c,hc,hr⟩ := h.leading hf
  rcases le_or_gt (toColex b) (toColex a) with hab | hab
  · exact .inl (finite_of_mag hr hab)
  have hd := G.mag_top _ _ hab
  rcases lt_or_gt_of_ne hc with hc | hc
  · exact .inr (.inr (hr.neg_left.diverges (neg_pos.mpr hc) hd))
  · exact .inr (.inl (hr.diverges hc hd))

theorem Rep.lead_top (h : Rep G f) (ht : Diverges f) :
    ∃ a b c, 0 < c ∧ toColex a < toColex b ∧ Ratio f (G.mag a b) c := by
  have hn : ¬ f =ᶠ[right] 0 := fun he =>
    not_tendsto_atTop_of_tendsto_nhds (tendsto_const_nhds.congr' he.symm) ht
  obtain ⟨a,b,c,hc,hr⟩ := h.leading hn
  have hp := hr.positive (ht.eventually_gt_atTop 0) (.of_forall (G.mag_pos _ _)) hc
  refine ⟨a,b,c,hp,lt_of_not_ge fun hab => ?_,hr⟩
  obtain ⟨_,hl⟩ := finite_of_mag hr hab
  exact not_tendsto_atTop_of_tendsto_nhds hl ht

theorem Rep.faster (h : Rep G f) (ht : Diverges f) (i : Fin G.n) (hi : i.val = 0) :
    Ratio (G.L i) f 0 := by
  obtain ⟨a,b,c,hp,hab,hr⟩ := h.lead_top ht
  simpa using (G.slowest a b i hi hab).trans (hr.inv hp.ne') (G.mag_top _ _ hab)

theorem Rep.compare (hf : Rep G f) (hg : Rep G g) (ft : Diverges f) (gt : Diverges g) :
    Ratio f g 0 ∨ Ratio g f 0 ∨ ∃ c > 0, Ratio f g c := by
  obtain ⟨a,b,c,hc,hab,h₁⟩ := hf.lead_top ft
  obtain ⟨u,v,d,hd,huv,h₂⟩ := hg.lead_top gt
  have ht := G.mag_top _ _ hab
  have ht' := G.mag_top _ _ huv
  rcases lt_trichotomy (toColex (b+u)) (toColex (a+v)) with hh | hh | hh
  · have hl : Ratio (G.mag a b) (G.mag u v) 0 := by
      change Tendsto (G.mag a b / G.mag u v) right (𝓝 0)
      rw [G.mag_div]
      exact G.mag_zero _ _ hh
    left
    simpa using (h₁.trans hl ht).trans (h₂.inv hd.ne') ht'
  · have hl : Ratio (G.mag a b) (G.mag u v) 1 := by
      change Tendsto (G.mag a b / G.mag u v) right (𝓝 1)
      rw [G.mag_div,toColex.injective hh,Graph.mag_self]
      exact tendsto_const_nhds
    refine .inr (.inr ⟨c*d⁻¹,mul_pos hc (inv_pos.mpr hd),?_⟩)
    simpa using (h₁.trans hl ht).trans (h₂.inv hd.ne') ht'
  · have hl : Ratio (G.mag u v) (G.mag a b) 0 := by
      change Tendsto (G.mag u v / G.mag a b) right (𝓝 0)
      rw [G.mag_div,add_comm u b,add_comm v a]
      exact G.mag_zero _ _ hh
    right; left
    simpa using (h₂.trans hl ht').trans (h₁.inv hc.ne') ht

end
end Dulac.Scales
