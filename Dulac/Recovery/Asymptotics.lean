module

public import Dulac.Recovery.WeightedEstimate

@[expose] public section

/-!
# Asymptotic expansion on the positive axis

Each coefficient of a weighted sum is a radial limit of a rescaled
remainder. In particular, it is independent of the presentation, even
when the parameters and the grid change. This proves the independence
and trace parts of Theorem 3.13. It does not assert that a flat weighted
sum vanishes.
-/

noncomputable section

open Filter Topology

namespace Dulac.Recovery.Presentation

universe u
variable {G H : Grid} {w v : Weights} {E : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  (p : Presentation G w E)

/-- Low polynomial of the weighted sum. -/
def trunc (b : ℝ) (T : ℂ) : E := ∑ a ∈ G.low b, power a T • p.coeff a

lemma hasSum_errorTerm (b : ℝ) {T : ℂ} (hT : T ∈ w.common) :
    HasSum (fun n ↦ p.errorTerm b n T) (p.value T - p.trunc b T) := by
  simp only [errorTerm,Ser.eval_cut,trunc]
  refine ((p.summable_norm hT).of_norm.hasSum).sub ?_
  exact hasSum_sum fun a _ ↦ ((p.summable_part_norm a).of_norm.hasSum).const_smul (power a T)

/-- Uniform radial remainder estimate for each fixed finite cutoff. -/
theorem error_bound (G : Grid) (w : Weights) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ K ≥ (0:ℝ), ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
      (p : Presentation G w V) (x : ℝ), w.base.L < x →
      ‖p.value x - p.trunc b x‖ ≤ K * Real.exp (-a*x) * p.cost := by
  obtain ⟨K,hk,h⟩ := errorTerm_bound.{u} G w ha hab
  refine ⟨K,hk,fun V _ _ _ p x hx ↦ ?_⟩
  have he := p.hasSum_errorTerm b (w.real_mem_common hx)
  have hn := p.summable.mul_left (K * Real.exp (-a*x))
  have hm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ h V p n x hx) hn
  rw [← he.tsum_eq,cost,← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hm).trans (hm.tsum_le_tsum (fun n ↦ h V p n x hx) hn)

theorem scaled_error {r b : ℝ} (hr : 0 ≤ r) (hb : r < b) :
    Tendsto (fun x : ℝ ↦ power (-r) x • (p.value x - p.trunc b x)) atTop (𝓝 0) := by
  obtain ⟨a,hra,hab⟩ := exists_between hb
  obtain ⟨K,_,h⟩ := error_bound.{u} G w (hr.trans hra.le) hab
  have he : Tendsto (fun x : ℝ ↦ Real.exp ((r-a)*x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hra))
  have ht := he.const_mul (K*p.cost)
  rw [mul_zero] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_gt_atTop w.base.L] with x hx
  rw [norm_smul,norm_power,Complex.ofReal_re,neg_neg]
  calc
    _ ≤ Real.exp (r*x) * (K * Real.exp (-a*x)*p.cost) :=
      mul_le_mul_of_nonneg_left (h E p x hx) (Real.exp_nonneg _)
    _ = _ := by rw [sub_mul,sub_eq_add_neg,Real.exp_add,neg_mul]; ring

lemma trunc_gap {r b : ℝ} (hr : r < b) (hgap : ∀ a ∈ G.points, r < a → b ≤ a)
    (T : ℂ) :
    p.trunc b T = power r T • p.coeff r + p.trunc r T := by
  by_cases h : r ∈ G.points
  · have he : G.low b = insert r (G.low r) := by
      ext a
      simp only [Grid.mem_low,Finset.mem_insert]
      constructor
      · rintro ⟨ha,hb⟩
        exact (le_of_not_gt (fun hx ↦ hb.not_ge (hgap a ha hx))).eq_or_lt.imp_right
          fun hx ↦ ⟨ha,hx⟩
      · rintro (rfl | ⟨ha,hx⟩)
        · exact ⟨h,hr⟩
        · exact ⟨ha,hx.trans hr⟩
    simp [trunc,he]
  · have he : G.low b = G.low r := by
      ext a
      simp only [Grid.mem_low]
      constructor
      · rintro ⟨ha,hb⟩
        refine ⟨ha,?_⟩
        rcases lt_trichotomy a r with hx | rfl | hx
        · exact hx
        · contradiction
        · exact (hb.not_ge (hgap a ha hx)).elim
      · exact fun hx ↦ ⟨hx.1,hx.2.trans hr⟩
    simp only [trunc,he,p.coeff_outside h,smul_zero,zero_add]

/-- Every coefficient is recovered recursively as an actual radial limit. -/
theorem radial_coeff {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun x : ℝ ↦ power (-r) x • (p.value x - p.trunc r x))
      atTop (𝓝 (p.coeff r)) := by
  obtain ⟨b,hb,hgap⟩ := G.exists_gap r
  have ht := (p.scaled_error hr hb).add_const (p.coeff r)
  rw [zero_add] at ht
  refine ht.congr' (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [p.trunc_gap hb hgap,smul_sub,smul_add,smul_smul,← power_add,neg_add_cancel,power_zero,
    one_smul,smul_sub]
  abel

theorem radial_zero : Tendsto (fun x : ℝ ↦ p.value x) atTop (𝓝 (p.coeff 0)) := by
  have he : G.low 0 = ∅ := by
    ext x
    simp only [Grid.mem_low,Finset.notMem_empty,iff_false,not_and]
    exact fun h ↦ (G.nonneg _ h).not_gt
  simpa only [neg_zero,power_zero,one_smul,trunc,he,Finset.sum_empty,sub_zero]
    using p.radial_coeff (le_refl 0)

lemma trunc_eq_sum {r : ℝ} {s : Finset ℝ} (hs : G.low r ⊆ s) (hr : ∀ a ∈ s, a < r) (T : ℂ) :
    p.trunc r T = ∑ a ∈ s, power a T • p.coeff a := by
  refine Finset.sum_subset hs fun a ha hn ↦ ?_
  have h : a ∉ G.points := fun hg ↦ hn (Grid.mem_low.mpr ⟨hg,hr a ha⟩)
  rw [p.coeff_outside h,smul_zero]

/-- Theorem 3.13(i). Eventual equality on the positive axis suffices,
even for different parameters or grids. -/
theorem coeff_eq_of_eventuallyEq (q : Presentation H v E)
    (he : ∀ᶠ x : ℝ in atTop, p.value x = q.value x) (a : ℝ) : p.coeff a = q.coeff a := by
  classical
  by_contra ha
  have hdis (x : ℝ) (h : p.coeff x ≠ q.coeff x) : x ∈ G.points ∨ x ∈ H.points := by
    by_contra! hn
    exact h ((p.coeff_outside hn.1).trans (q.coeff_outside hn.2).symm)
  let s := (G.low (a+1) ∪ H.low (a+1)).filter (fun x ↦ p.coeff x ≠ q.coeff x)
  have hs (x : ℝ) (hx : x < a+1) (h : p.coeff x ≠ q.coeff x) : x ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_union.mpr ?_,h⟩
    exact (hdis x h).imp (fun hj ↦ Grid.mem_low.mpr ⟨hj,hx⟩)
      (fun hj ↦ Grid.mem_low.mpr ⟨hj,hx⟩)
  have ha' := hs a (lt_add_one _) ha
  let r := s.min' ⟨a,ha'⟩
  have hr : r ∈ s := Finset.min'_mem _ _
  have hd := (Finset.mem_filter.mp hr).2
  have hp : 0 ≤ r := (hdis r hd).elim (G.nonneg r) (H.nonneg r)
  have hlow (x : ℝ) (hx : x < r) : p.coeff x = q.coeff x := by
    by_contra hn
    have hl : r ≤ a := Finset.min'_le _ _ ha'
    exact hx.not_ge (Finset.min'_le _ _ (hs x (hx.trans_le hl |>.trans (lt_add_one _)) hn))
  have htr (T : ℂ) : p.trunc r T = q.trunc r T := by
    have hm (x : ℝ) (hx : x ∈ G.low r ∪ H.low r) : x < r :=
      (Finset.mem_union.mp hx).elim (fun hu ↦ (Grid.mem_low.mp hu).2)
        (fun hu ↦ (Grid.mem_low.mp hu).2)
    rw [p.trunc_eq_sum Finset.subset_union_left hm,q.trunc_eq_sum Finset.subset_union_right hm]
    exact Finset.sum_congr rfl fun x hx ↦ by rw [hlow x (hm x hx)]
  apply hd
  refine tendsto_nhds_unique ((p.radial_coeff hp).congr' ?_) (q.radial_coeff hp)
  filter_upwards [he] with x hx
  rw [hx,htr]

end Dulac.Recovery.Presentation
