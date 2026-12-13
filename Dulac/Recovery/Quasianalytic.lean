module

public import Dulac.Recovery.Descent
public import Dulac.Recovery.Connected
public import Dulac.Recovery.Asymptotics
public import Dulac.Recovery.Operations

@[expose] public section

/-!
# Scalar recovery for weighted sums (Theorem 3.13)

Theorem `Presentation.recovery` proves that vanishing coefficients force
the actual sum to vanish on the entire common domain. The equivalence
`Presentation.eqOn_iff` compares any two presentations, without assuming
that the generalized-power expansions converge. The proof replaces
integral transforms by a maximum principle on overlapping slabs.
-/

noncomputable section

open Filter Set Topology
open scoped NNReal

namespace Dulac.Recovery

lemma Weights.terminal_strip (w : Weights) :
    ∃ S : Strip, (∀ s, w.covers S.W s) ∧ ∀ᶠ x : ℝ in atTop,
      ∀ z : ℂ, |z.im| ≤ S.W → z.re ∈ Icc (x-1) (x+1) → z ∈ w.common := by
  let u := insert 1 (w.orders.erase 0)
  have hu : u.Nonempty := Finset.insert_nonempty ..
  let b := u.min' hu
  have hb : 0 < (b:ℝ) := by
    apply NNReal.coe_pos.mpr
    apply pos_iff_ne_zero.mpr
    have h : b ∈ u := Finset.min'_mem _ _
    rcases Finset.mem_insert.mp h with h | h
    · simp [h]
    · exact (Finset.mem_erase.mp h).1
  have ha : 0 < w.angle := (half_pos Real.pi_pos).trans w.wide
  let S := Strip.mk (w.angle*b/2) (half_pos (mul_pos ha hb))
  have hl (a : ℝ≥0) (hm : a ∈ w.orders) (hn : a ≠ 0) : S.W < w.angle*a := by
    have he : (b:ℝ) ≤ a := Finset.min'_le u a
      (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hn,hm⟩))
    exact (half_lt_self (mul_pos ha hb)).trans_le (mul_le_mul_of_nonneg_left he ha.le)
  refine ⟨S,?_,?_⟩
  · intro s a hm hle
    have he : a = 0 := by_contra (fun hn ↦ (hl a hm hn).not_ge hle)
    simp [he]
  · filter_upwards [w.angular_core S.W (s := 0) le_rfl 0 (by simp)] with x hx z hz he
    have h := hx z hz he 0 (by simp [idx])
    exact ⟨by simpa using h,fun a hm hn ↦ hz.trans_lt (hl a hm hn)⟩

namespace Presentation

variable {G : Grid} {w : Weights} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  (p : Presentation G w E)

/-- On a strip contained in every summand domain the exact sum replaces
the approximants. There are now no jumps to absorb. -/
lemma terminal_vanishing (hz : ∀ a, p.coeff a = 0) (hp : p.cost ≤ 1) :
    ∃ W > (0:ℝ), ∀ᶠ x : ℝ in atTop, ∀ z : ℂ, |z.im| ≤ W → z.re = x → p.value z = 0 := by
  obtain ⟨S,hS,hdom⟩ := w.terminal_strip
  have hc : ∀ᶠ x : ℝ in atTop, S.slab.Control S.F (fun _ ↦ p.value) S.N (fun _ ↦ 0) S.freq x := by
    filter_upwards [hdom] with x hx
    have h (z : ℂ) (hz : z ∈ S.slab.band x) := hx z (S.angle hz) hz.2
    exact S.control (fun z hz ↦ p.holomorphic.differentiableAt (w.isOpen_common.mem_nhds (h z hz)))
      (fun z hz ↦ (p.norm_value (h z hz)).trans hp) (by simp)
  let r := S.freq+1
  have hr : S.freq < r := lt_add_one _
  have hr' := S.freq_pos.trans hr
  let q := r+1
  let s := q+1
  have hq : r < q := lt_add_one _
  have hs : q < s := lt_add_one _
  have hf : S.slab.Flat S.F (fun _ ↦ p.value) := by
    apply S.flat hr
    have ht := p.descent hz hp (hr'.trans (hq.trans hs)) S.W S.pos.le (hS _) q (hr'.trans hq) hs
    filter_upwards [ht,hdom,small_compare hr' hq 0,idx_error w.grows (hr'.trans hq) hs p.cost]
      with x hx hd hsmall hi z hW he
    have hj := hd z hW (by simp [he])
    have hn : ‖p.value z - p.approx s x z‖ ≤ small q x := (p.norm_value_diff hj).trans hi.le
    rw [add_zero] at hsmall
    linarith [hx z hW he,norm_le_norm_add_norm_sub' (p.value z) (p.approx s x z)]
  exact ⟨S.W/2,half_pos S.pos,S.vanish (half_pos S.pos).le (half_lt_self S.pos) hc hf⟩

lemma recovery_of_cost_le (h : ∀ a, p.coeff a = 0) (hp : p.cost ≤ 1)
    {z : ℂ} (hz : z ∈ w.common) : p.value z = 0 := by
  obtain ⟨W,hW,ht⟩ := p.terminal_vanishing h hp
  obtain ⟨t,ht⟩ := eventually_atTop.mp ht
  let x := max w.base.L t + 1
  have hx : (x:ℂ) ∈ w.common := w.real_mem_common ((le_max_left _ _).trans_lt (lt_add_one _))
  have he : p.value =ᶠ[𝓝 (x:ℂ)] 0 := by
    have h₁ : t < (x:ℂ).re := (le_max_right _ _).trans_lt (lt_add_one _)
    have h₂ : |(x:ℂ).im| < W := by simpa using hW
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds h₁,
      (isOpen_lt Complex.continuous_im.abs continuous_const).mem_nhds h₂] with u hu hu'
    exact ht u.re hu.le u hu'.le rfl
  exact (p.holomorphic.analyticOnNhd w.isOpen_common).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    w.preconnected hx he hz

/-- **Weighted quasianalyticity**, Theorem 3.13(ii). -/
theorem recovery (h : ∀ a, p.coeff a = 0) {z : ℂ} (hz : z ∈ w.common) : p.value z = 0 := by
  let a : ℂ := ((p.cost+1:ℝ):ℂ)⁻¹
  have hp : 0 < p.cost+1 := by linarith [p.cost_nonneg]
  have ha : a ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne')
  have hm : (p.scale a).cost ≤ 1 := by
    rw [cost_scale,show ‖a‖ = (p.cost+1)⁻¹ by
      simp only [a,norm_inv,Complex.norm_real,Real.norm_of_nonneg hp.le],inv_mul_le_iff₀ hp]
    linarith
  have he := (p.scale a).recovery_of_cost_le (by intro x; simp [coeff_scale,h]) hm hz
  rw [value_scale _ _ hz] at he
  exact (smul_eq_zero.mp he).resolve_left ha

/-- Both directions of scalar recovery for any two presentations. -/
theorem eqOn_iff (q : Presentation G w E) :
    Set.EqOn p.value q.value w.common ↔ ∀ a ∈ G.points, p.coeff a = q.coeff a := by
  constructor
  · intro h a _
    exact p.coeff_eq_of_eventuallyEq q ((eventually_gt_atTop w.base.L).mono
      fun x hx ↦ h (w.real_mem_common hx)) a
  · intro h z hz
    have he (a : ℝ) : (p.plus (q.scale (-1))).coeff a = 0 := by
      rw [coeff_plus,coeff_scale,neg_one_smul,← sub_eq_add_neg,sub_eq_zero]
      by_cases ha : a ∈ G.points
      · exact h a ha
      · rw [p.coeff_outside ha,q.coeff_outside ha]
    have hh := (p.plus (q.scale (-1))).recovery he hz
    rwa [value_plus _ _ hz,value_scale _ _ hz,neg_one_smul,← sub_eq_add_neg,sub_eq_zero] at hh

end Presentation
end Dulac.Recovery
