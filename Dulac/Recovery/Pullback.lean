module

public import Dulac.Recovery.FunctionalCalculus
public import Dulac.Recovery.Growth
public import Dulac.Recovery.Naturality

@[expose] public section

/-!
# Bounded additive changes in logarithmic coordinates

A bounded displacement of the logarithmic coordinate maps every
sufficiently deep core into the original one. If the displacement
belongs to the pure-power closure, so does the pullback of every
element of the original closure.
-/

noncomputable section

open Set Filter Topology
open scoped BoundedContinuousFunction

namespace Dulac.Recovery

theorem Core.translate (d : Core) (M : ℝ) :
    ∃ L, ∀ (e : Core), L ≤ e.L → d.κ ≤ e.κ →
      ∀ z ∈ e.domain, ∀ t : ℂ, ‖t‖ ≤ M → z+t ∈ d.domain := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (d.L+M)).and
      (dominates_log zero_lt_one d.pos.le (M+d.L+d.κ*(Real.log 2-Real.log d.L))))
  refine ⟨L,fun e he hk z hz t ht ↦ ?_⟩
  obtain ⟨hl,hl'⟩ := hL _ he
  have hr : -M ≤ t.re := (neg_le_neg ht).trans (abs_le.mp (Complex.abs_re_le_norm _)).1
  have hw : d.L < (z+t).re := by rw [Complex.add_re]; linarith [hz.1]
  have hn : ‖z+t‖ ≤ 2*‖z‖ := by
    linarith [d.Lpos,Complex.re_le_norm z,norm_add_le z t,hz.1]
  have hp := (d.Lpos.trans hw).trans_le (Complex.re_le_norm _)
  have hp' := (e.Lpos.trans hz.1).trans_le (Complex.re_le_norm z)
  have hlog := mul_le_mul_of_nonneg_left (Real.log_le_log hp hn) d.pos.le
  rw [Real.log_mul (by norm_num) hp'.ne'] at hlog
  have hj := mul_le_mul_of_nonneg_right hk
    (sub_nonneg.mpr (Real.log_le_log e.Lpos (hz.1.le.trans (Complex.re_le_norm z))))
  refine ⟨hw,?_⟩
  have hg := hz.2
  unfold Core.gain at hg ⊢
  rw [Complex.add_re]
  linarith

namespace Ser

variable {G : Grid} {d e : Core}

theorem pull (hg : G.FG) (f : Ser G d ℂ) (v : Ser G e ℂ)
    (h : ∀ z : e.domain, z.val + point G e ℂ z v ∈ d.domain) :
    ∃ g : Ser G e ℂ, ∀ z : e.domain, point G e ℂ z g =
      point G d ℂ ⟨z.val + point G e ℂ z v,h z⟩ f := by
  let u : C(e.domain,d.domain) := ⟨fun z ↦ ⟨z.val + v.val z,h z⟩,
    (continuous_subtype_val.add v.val.continuous).subtype_mk _⟩
  let C := (BoundedContinuousFunction.compContinuousCLM ℂ ℂ u).comp (Ser G d ℂ).subtypeL
  have hc : IsClosed ((Ser G e ℂ) : Set (e.domain →ᵇ ℂ)) := isClosed_closure
  have hm : C f ∈ Ser G e ℂ := by
    refine term_induction (P := fun v ↦ C v ∈ Ser G e ℂ)
      (hc.preimage C.continuous) (by simp) ?_ ?_ f
    · intro v w hv hw; rw [map_add]; exact (Ser G e ℂ).add_mem hv hw
    · intro a ha c
      obtain ⟨P,hP⟩ := exp hg (-(a:ℂ) • v)
      let Q := product (fun _ h _ h' ↦ hg.add_mem h h') (term ℂ e ha c) P
      suffices he : C (term ℂ d ha c) = Q.val by rw [he]; exact Q.property
      ext z
      change point G d ℂ (u z) (term ℂ d ha c) = point G e ℂ z Q
      simp only [Q,point_product,point_term,hP,map_smul,smul_eq_mul]
      change power a (z.val + point G e ℂ z v) * c = _
      unfold power
      rw [mul_add,Complex.exp_add]
      ring
  exact ⟨⟨C f,hm⟩,fun _ ↦ rfl⟩

/-- A zero trace implies a uniformly small norm after sufficient restriction. -/
lemma small_of_trace {f : Ser G d ℂ} (hf : coeff G d ℂ 0 f = 0) {ε : ℝ} (he : 0 < ε) :
    ∃ L, ∀ z : d.domain, L ≤ z.val.re → ‖point G d ℂ z f‖ ≤ ε := by
  let l := comap (fun z : d.domain ↦ z.val.re) atTop
  have ht := tendsto_coeff_zero f (T := id) (l := l) tendsto_comap
  rw [hf] at ht
  have hu := Metric.tendsto_nhds.mp ht ε he
  obtain ⟨L,hL⟩ := eventually_atTop.mp (eventually_comap.mp hu)
  exact ⟨L,fun z hz ↦ by simpa using (hL z.val.re hz z rfl).le⟩

end Ser
end Dulac.Recovery
