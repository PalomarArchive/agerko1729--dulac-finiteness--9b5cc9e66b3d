module

public import Dulac.Recovery.Winding

@[expose] public section

/-!
# Comparison estimates for the descent in shrinking orders
-/

noncomputable section

open Filter

namespace Dulac.Recovery

/-- Superexponential decay in a real log-coordinate. -/
def small (q x : ℝ) : ℝ := Real.exp (-Real.exp (q*x))

lemma exp_grows {q : ℝ} (hq : 0 < q) (A : ℝ) :
    ∀ᶠ x : ℝ in atTop, A ≤ Real.exp (q*x) :=
  (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hq)).eventually (eventually_ge_atTop _)

lemma dominates_exp {p q : ℝ} (hp : p < q) (A : ℝ) :
    ∀ᶠ x : ℝ in atTop, A * Real.exp (p*x) ≤ Real.exp (q*x) := by
  filter_upwards [exp_grows (sub_pos.mpr hp) A] with x hx
  rw [sub_mul,Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at hx
  exact hx

lemma dominates_linear {q : ℝ} (hq : 0 < q) (A B : ℝ) :
    ∀ᶠ x : ℝ in atTop, A*x + B ≤ Real.exp (q*x) := by
  let C := max (max (A/(q/2)) B) 0
  have hc : 0 ≤ C := le_max_right _ _
  have ha : A ≤ C*(q/2) := (div_le_iff₀ (half_pos hq)).mp
    ((le_max_left _ _).trans (le_max_left _ _))
  have hb : B ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  filter_upwards [eventually_ge_atTop 0,dominates_exp (half_lt_self hq) C] with x hx hd
  refine le_trans ?_ hd
  have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (q/2*x)) hc
  linarith [mul_le_mul_of_nonneg_right ha hx]

lemma dominates_log {q : ℝ} (hq : 0 < q) {A : ℝ} (hA : 0 ≤ A) (B : ℝ) :
    ∀ᶠ x : ℝ in atTop, A*Real.log x + B ≤ q*x := by
  let c := (q/2)/(A+1)
  have hc : 0 < c := div_pos (half_pos hq) (by positivity)
  have hca : A*c ≤ q/2 := by
    have he : c*(A+1)=q/2 := div_mul_cancel₀ _ (by positivity)
    linarith
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop ((B-A*(1+Real.log c))/(q/2))]
    with x hx hB
  have hlog := Real.log_le_sub_one_of_pos (mul_pos hc hx)
  rw [Real.log_mul hc.ne' hx.ne'] at hlog
  rw [div_le_iff₀ (half_pos hq)] at hB
  linarith [mul_le_mul_of_nonneg_right hca hx.le,mul_le_mul_of_nonneg_left hlog hA]

lemma small_le_exp {q : ℝ} (hq : 0 < q) (A B : ℝ) :
    ∀ᶠ x : ℝ in atTop, small q x ≤ Real.exp (-A*x - B) := by
  filter_upwards [dominates_linear hq A B] with x hx
  exact Real.exp_le_exp.mpr (by linarith)

lemma small_compare {p q : ℝ} (hp : 0 < p) (hpq : p < q) (c : ℝ) :
    ∀ᶠ x : ℝ in atTop, 2*small q x ≤ small p (x+c) := by
  have hq := hp.trans hpq
  filter_upwards [dominates_exp hpq (2*Real.exp (p*c)),
    exp_grows hq (2*Real.log 2)] with x hx hy
  rw [small,small,← Real.exp_log (by norm_num : (0:ℝ)<2),← Real.exp_add,Real.exp_le_exp,
    mul_add,Real.exp_add]
  linarith

lemma eventual_shift {P : ℝ → Prop} (h : ∀ᶠ x : ℝ in atTop, P x) (d : ℝ) :
    ∀ᶠ x : ℝ in atTop, P (x+d) := by
  obtain ⟨t,ht⟩ := eventually_atTop.mp h
  exact (eventually_ge_atTop (t-d)).mono (fun x hx ↦ ht _ (by linarith))

lemma eventual_uniform {P : ℝ → Prop} (h : ∀ᶠ x : ℝ in atTop, P x) :
    ∀ᶠ x : ℝ in atTop, ∀ y ≥ x, P y := by
  obtain ⟨t,ht⟩ := eventually_atTop.mp h
  exact (eventually_ge_atTop t).mono fun x hx y hy ↦ ht y (hx.trans hy)

lemma eventual_nat {P : ℝ → Prop} (h : ∀ᶠ x : ℝ in atTop, P x) (X : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, P (X+n) := by
  obtain ⟨t,ht⟩ := eventually_atTop.mp h
  obtain ⟨N,hN⟩ := exists_nat_gt (t-X)
  exact ⟨N,fun n hn ↦ ht _ (by linarith [show (N:ℝ) ≤ n from Nat.cast_le.mpr hn])⟩

/-- The error allowed at the nth seam absorbs the growth of the multiplier. -/
lemma seam_budget {q a b : ℝ} (hq : 0 < q) (ha : 0 ≤ a) (h : a+b < q) :
    ∀ᶠ X : ℝ in atTop, ∀ n : ℕ,
      Real.exp (Real.exp (a*X) * Real.exp (b*(X+n+1))) * small q (X+n)
        ≤ (1/2:ℝ)^n / 8 := by
  filter_upwards [eventually_ge_atTop 0, eventual_uniform (dominates_exp h (2*Real.exp b)),
    eventual_uniform (dominates_linear hq (2*Real.log 2) (2*Real.log 8))]
    with X hX hy hz n
  let t := X+(n:ℝ)
  have ht : X ≤ t := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hm : 2*(Real.exp (a*X) * Real.exp (b*(t+1))) ≤ Real.exp (q*t) := by
    refine le_trans ?_ (hy t ht)
    rw [mul_assoc,← Real.exp_add,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left ht ha])
  have hs : (1/2:ℝ)^n/8 = Real.exp (-((n:ℝ)*Real.log 2) - Real.log 8) := by
    rw [Real.exp_sub,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num),
      Real.exp_log (by norm_num),one_div,inv_pow]
  have hc := hz t ht
  have hpos := Real.log_pos (show (1:ℝ)<2 by norm_num)
  rw [small,hs,← Real.exp_add,Real.exp_le_exp]
  dsimp only [t] at hm hc
  linarith [mul_nonneg hX hpos.le]

end Dulac.Recovery
