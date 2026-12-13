module

public import Dulac.Recovery.Angles
public import Dulac.Recovery.Strip

@[expose] public section

/-!
# Finite descent in the orders

An order `ω` satisfying `ω s ≥ 1` prevents the use of the full
winding slab at truncation rate `s`. Choose the smallest such order.
The hypothesis `θ > π/2` gives a wider admissible angular strip on
which a *previously established* decay rate exceeds `π/(2W)`. Apply
the strip maximum principle to obtain the new rate. The induction is
on the finite number of obstructing orders.
-/

noncomputable section

open Filter Set
open scoped NNReal

namespace Dulac.Recovery

namespace Weights

variable (w : Weights)

def bad (s : ℝ) : Finset ℝ≥0 := w.orders.filter (fun a ↦ 1 ≤ (a:ℝ)*s)

lemma wider {W s : ℝ} (hV : 0 ≤ W) (hW : w.covers W s)
    (hn : (w.bad s).Nonempty) :
    ∃ (S : Strip) (t : ℝ), W < S.W ∧ w.covers S.W s ∧ S.freq < t ∧ t < s ∧
      (w.bad t).card < (w.bad s).card := by
  let a := (w.bad s).min' hn
  have ha : a ∈ w.bad s := Finset.min'_mem _ _
  obtain ⟨ha',hbad⟩ := Finset.mem_filter.mp ha
  have hpos : 0 < (a:ℝ) := by
    rcases (show 0 ≤ (a:ℝ) from a.prop).eq_or_lt with he | he
    · rw [← he,zero_mul] at hbad; linarith
    · exact he
  have hangle : 0 < w.angle := (half_pos Real.pi_pos).trans w.wide
  have hless : W < w.angle*a := lt_of_not_ge (fun hx ↦ (hW a ha' hx).not_ge hbad)
  obtain ⟨Y,hY,hY'⟩ := exists_between (max_lt hless (mul_lt_mul_of_pos_right w.wide hpos))
  have hWY := (le_max_left _ _).trans_lt hY
  have hπ := (le_max_right _ _).trans_lt hY
  let S := Strip.mk Y (hV.trans_lt hWY)
  have hf : S.freq < 1/(a:ℝ) :=
    (div_lt_div_iff₀ S.pos hpos).mpr (by simpa using hπ)
  obtain ⟨t,ht,ht'⟩ := exists_between hf
  have hts : t < s := ht'.trans_le ((div_le_iff₀ hpos).mpr (by simpa [mul_comm] using hbad))
  refine ⟨S,t,hWY,?_,ht,hts,?_⟩
  · intro b hb hbw
    by_contra! h
    have hm : b ∈ w.bad s := Finset.mem_filter.mpr ⟨hb,h⟩
    have hab : (a:ℝ) ≤ b := Finset.min'_le (w.bad s) b hm
    exact hY'.not_ge ((mul_le_mul_of_nonneg_left hab hangle.le).trans hbw)
  · apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · intro b hb
      obtain ⟨hb,h⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨hb,h.trans (mul_le_mul_of_nonneg_left hts.le b.prop)⟩
    · intro he
      have hm : a ∈ w.bad t := he.symm ▸ ha
      have h := (Finset.mem_filter.mp hm).2
      linarith [(lt_div_iff₀ hpos).mp ht']

end Weights

namespace Presentation

variable {G : Grid} {w : Weights} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] (p : Presentation G w E)

lemma control_strip (hp : p.cost ≤ 1) (S : Strip) {s q : ℝ}
    (hW : w.covers S.W s) (hq : 0 < q) (hqs : q < s) :
    ∀ᶠ x : ℝ in atTop, S.slab.Control S.F (p.approx s) S.N (small q) S.freq x := by
  have hs := hq.trans hqs
  have h := w.angular_dom hs.le hW
  filter_upwards [h,eventual_shift h 1,idx_error w.grows hq hqs p.cost] with x hx hx' he
  have hdom (z : ℂ) (hz : z ∈ S.slab.band x) := hx z (S.angle hz) hz.2
  refine S.control (fun z hz ↦ p.diff_initial (hdom z hz))
    (fun z hz ↦ (p.norm_initial (hdom z hz)).trans hp) ?_
  intro z hz hl
  refine (p.norm_initial_diff (idx_mono (by linarith)) ?_).trans he.le
  apply hx' z (show |z.im| < S.W from hz).le
  exact ⟨by linarith [hl.1],by linarith [hl.2]⟩

lemma flat_strip (S : Strip) {t s : ℝ} (ht : S.freq < t) (hs : t ≤ s)
    (hW : w.covers S.W s) (hsmall : p.AngularSmall t) :
    S.slab.Flat S.F (p.approx s) := by
  obtain ⟨r,hr,hrt⟩ := exists_between ht
  obtain ⟨q,hq,hqt⟩ := exists_between hrt
  have hr' := S.freq_pos.trans hr
  have hq' := hr'.trans hq
  apply S.flat hr
  filter_upwards [hsmall S.W S.pos.le (Weights.covers_mono hW hs) q hq' hqt,
    idx_error w.grows hq' hqt p.cost, w.angular_dom (hq'.trans_le (hqt.le.trans hs)).le hW,
    eventually_ge_atTop 0,small_compare hr' hq 0] with x hx hi hdom hx' hc z hz he
  have hd : ‖p.approx s x z - p.approx t x z‖ ≤ small q x :=
    (p.norm_initial_diff (idx_mono (mul_le_mul_of_nonneg_right hs hx'))
      (hdom z hz (by simp [he]))).trans hi.le
  rw [add_zero] at hc
  linarith [hx z hz he,norm_le_norm_add_norm_sub' (p.approx s x z) (p.approx t x z)]

variable [CompleteSpace E]

/-- A flat weighted presentation has small truncations at every admissible
rate. -/
theorem descent (hz : ∀ a, p.coeff a = 0) (hp : p.cost ≤ 1)
    {s : ℝ} (hs : 0 < s) : p.AngularSmall s := by
  suffices h : ∀ n : ℕ, ∀ s : ℝ, 0 < s → (w.bad s).card = n → p.AngularSmall s by
    exact h _ s hs rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hs hn
    by_cases h : (w.order:ℝ)*s < 1
    · exact p.angular_initial hz hp hs h
    have hne : (w.bad s).Nonempty :=
      ⟨w.order,Finset.mem_filter.mpr ⟨Finset.max'_mem _ _,le_of_not_gt h⟩⟩
    intro W hw hW r hr hrs
    obtain ⟨S,t,hWS,hS,ht,hts,hcard⟩ := w.wider hw hW hne
    have hsmall := ih _ (hcard.trans_eq hn) t (S.freq_pos.trans ht) rfl
    obtain ⟨q,hq,hqs⟩ := exists_between (max_lt (ht.trans hts) hrs)
    have hrq := (le_max_right _ _).trans_lt hq
    exact S.upgrade hw hWS ((le_max_left _ _).trans_lt hq) hr hrq
      (p.control_strip hp S hS (hr.trans hrq) hqs)
      (p.flat_strip S ht hts.le hS hsmall)

end Presentation
end Dulac.Recovery
