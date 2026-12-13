module

public import Dulac.Recovery.LogSlab

@[expose] public section

/-!
# From the winding coordinate to angular strips
-/

noncomputable section

open Set Filter
open scoped NNReal

namespace Dulac.Recovery

/-- When the angle condition does not give room on a strip, every
corresponding radial condition must permit truncation at this rate. -/
def Weights.covers (w : Weights) (W s : ℝ) : Prop :=
  ∀ a ∈ w.orders, w.angle*(a:ℝ) ≤ W → (a:ℝ)*s < 1

lemma Weights.covers_mono {w : Weights} {W s r : ℝ} (h : w.covers W s) (hr : r ≤ s) :
    w.covers W r :=
  fun a ha hW ↦ (mul_le_mul_of_nonneg_left hr a.prop).trans_lt (h a ha hW)

/-- The winding level differs sublinearly from `Re T` in every fixed strip. -/
lemma Core.level_angular (d : Core) (W : ℝ) {c : ℝ} (hc : c < 1) :
    ∀ᶠ x : ℝ in atTop, ∀ z : ℂ, |z.im| ≤ W → z.re ∈ Icc (x-1) (x+1) →
      z ∈ d.logSlab.dom ∧ c*x ≤ d.logSlab.level z := by
  filter_upwards [eventually_gt_atTop 2,eventually_ge_atTop (W+1),
    dominates_log (sub_pos.mpr hc) d.pos.le (d.κ*Real.log 2+1)] with x hx hW hlog z hj hy
  have hh : 1 < z.re := by linarith [hy.1]
  have hb : ‖z‖ ≤ 2*x := by
    have h := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos (by linarith : 0 < z.re)] at h
    linarith [hy.2]
  have hpos : 0 < ‖z‖ := (zero_lt_one.trans hh).trans_le (Complex.re_le_norm _)
  have h := mul_le_mul_of_nonneg_left (Real.log_le_log hpos hb) d.pos.le
  rw [Real.log_mul (by norm_num) (by linarith)] at h
  rw [Core.logSlab_level]
  exact ⟨hh,by linarith [hy.1]⟩

lemma Weights.angular_core (w : Weights) (W : ℝ) {s : ℝ} (hs : 0 ≤ s) (a : ℝ≥0)
    (ha : (a:ℝ)*s < 1) :
    ∀ᶠ x : ℝ in atTop, ∀ z : ℂ, |z.im| ≤ W → z.re ∈ Icc (x-1) (x+1) →
      ∀ i < idx s x, z ∈ (w.shrink i a).domain := by
  obtain ⟨c,hac,hc⟩ := exists_between ha
  let B := w.base.L + (a:ℝ)*Real.log 2
  filter_upwards [eventually_gt_atTop 0,w.base.level_angular W hc,
    eventually_gt_atTop (B/(c-a*s)),
    eventually_gt_atTop ((B-w.base.κ*Real.log w.base.L)/(c-a*s))]
    with x hx hlevel hB hB' z hz hzr i hi
  obtain ⟨hm,hl⟩ := hlevel z hz hzr
  have hr := hl.trans (w.base.logSlab_level_le (subset_closure hm))
  rw [Core.logSlab_level] at hl
  rw [div_lt_iff₀ (sub_pos.mpr hac)] at hB hB'
  have hj := mul_le_mul_of_nonneg_left (idx_log (mul_nonneg hs hx.le) hi)
    (show (0:ℝ) ≤ a from a.prop)
  have hlow : w.base.L ≤ (w.shrink i a).L :=
    le_add_of_nonneg_right (mul_nonneg a.prop
      (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg i))))
  have hk := mul_le_mul_of_nonneg_left (Real.log_le_log w.base.Lpos hlow) w.base.pos.le
  have hle : (w.shrink i a).L ≤ B+(a:ℝ)*s*x := by
    change w.base.L + (a:ℝ)*Real.log (i+1) ≤ _
    dsimp only [B]
    linarith
  refine ⟨by linarith,?_⟩
  change 0 < z.re - (w.shrink i a).L - w.base.κ*(Real.log ‖z‖ - Real.log (w.shrink i a).L)
  linarith

lemma Weights.angular_dom (w : Weights) {W s : ℝ} (hs : 0 ≤ s) (hW : w.covers W s) :
    ∀ᶠ x : ℝ in atTop, ∀ z : ℂ, |z.im| ≤ W → z.re ∈ Icc (x-1) (x+1) →
      ∀ i < idx s x, z ∈ w.dom i := by
  have hcore := w.angular_core W hs 0 (by simp)
  have h : ∀ᶠ x : ℝ in atTop, ∀ a ∈ w.orders, ∀ z : ℂ, |z.im| ≤ W →
      z.re ∈ Icc (x-1) (x+1) → ∀ i < idx s x,
      |z.im| < w.angle * a ∨ z ∈ (w.shrink i a).domain := by
    rw [Finset.eventually_all]
    intro a ha
    rcases lt_or_ge W (w.angle*a) with h | h
    · exact Eventually.of_forall fun _ _ hz _ _ _ ↦ Or.inl (hz.trans_lt h)
    · filter_upwards [w.angular_core W hs a (hW a ha h)] with x hx z hz hr i hi
      exact Or.inr (hx z hz hr i hi)
  filter_upwards [hcore,h] with x hx hh z hz hr i hi
  exact ⟨by simpa using hx z hz hr i hi,fun a ha ↦ hh a ha z hz hr i hi⟩

namespace Presentation

variable {G : Grid} {w : Weights} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  (p : Presentation G w E)

/-- Superexponential smallness at every admissible width and every
exponent strictly below the truncation rate. -/
def AngularSmall (s : ℝ) : Prop := ∀ W, 0 ≤ W → w.covers W s → ∀ r, 0 < r → r < s →
  ∀ᶠ x : ℝ in atTop, ∀ z : ℂ, |z.im| ≤ W → z.re = x → ‖p.approx s x z‖ ≤ small r x

lemma angular_initial (hz : ∀ a, p.coeff a = 0) (hp : p.cost ≤ 1)
    {s : ℝ} (hs : 0 < s) (hs' : (w.order:ℝ)*s < 1) : p.AngularSmall s := by
  intro W _ hW r hr hrs
  obtain ⟨q,hrq,hqs⟩ := exists_between hrs
  have hq := hr.trans hrq
  obtain ⟨c,hc,hc'⟩ := exists_between ((div_lt_one hq).mpr hrq)
  have hrc : r < q*c := by simpa [mul_comm] using (div_lt_iff₀ hq).mp hc
  have hc₀ : 0 < c := (div_pos hr hq).trans hc
  have ht : Tendsto (fun x : ℝ ↦ c*x) atTop atTop := tendsto_id.const_mul_atTop hc₀
  filter_upwards [w.base.level_angular W hc',w.angular_dom hs.le hW,
    ht.eventually (eventual_uniform (p.logSlab_small hz hp hq hqs hs')),
    ht.eventually (eventual_uniform (idx_error w.grows hq hqs p.cost)),small_compare hr hrc 0]
    with x hx hdom hsmall hi hcomp z hW he
  have hband : z.re ∈ Icc (x-1) (x+1) := by simp [he]
  let y := w.base.logSlab.level z
  obtain ⟨hm,hl⟩ := hx z hW hband
  have hy : y ≤ x := (w.base.logSlab_level_le (subset_closure hm)).trans_eq he
  have hd : ‖p.approx s x z - p.approx s y z‖ ≤ small q y :=
    (p.norm_initial_diff (idx_mono (mul_le_mul_of_nonneg_left hy hs.le))
      (hdom z hW hband)).trans (hi y hl).le
  have hh := hsmall y hl z hm rfl
  have hj : small q y ≤ small (q*c) x := by
    rw [small,small,Real.exp_le_exp,neg_le_neg_iff,Real.exp_le_exp,mul_assoc]
    exact mul_le_mul_of_nonneg_left hl hq.le
  rw [add_zero] at hcomp
  linarith [norm_le_norm_add_norm_sub' (p.approx s x z) (p.approx s y z)]

end Presentation
end Dulac.Recovery
