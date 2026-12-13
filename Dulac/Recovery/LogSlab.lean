module

public import Dulac.Recovery.Prefix
public import Dulac.Recovery.Upgrade
public import Dulac.Recovery.Trace

@[expose] public section

/-!
# Slabs in the logarithmic coordinate

At level `Re T - κ log ‖T‖` growing like `x`, exponentially many
summands are defined and have core gain at least a positive multiple
of `x`. Cancellation of all collected coefficients gives uniform
flatness of their partial sum on the entire slab.
-/

noncomputable section

open Filter Set Topology

namespace Dulac.Recovery

/-- Holomorphic coordinate for the initial (winding) slabs. -/
def Core.logSlab (d : Core) : Slab where
  dom := {z | 1 < z.re}
  hOpen := isOpen_lt continuous_const Complex.continuous_re
  H z := z - d.κ * Complex.log z
  diff z hz := by
    have h : 1 ≤ z.re := closure_minimal (fun (y : ℂ) hx ↦ (show 1 < y.re from hx).le)
      (isClosed_le continuous_const Complex.continuous_re) hz
    have hd : DifferentiableAt ℂ Complex.log z := differentiableAt_id.clog (Or.inl (zero_lt_one.trans_le h))
    fun_prop

lemma Core.logSlab_level (d : Core) (z : ℂ) :
    d.logSlab.level z = z.re - d.κ * Real.log ‖z‖ := by
  simp [Slab.level,logSlab,Complex.log_re,Complex.mul_re]

lemma Core.logSlab_closure (d : Core) {z : ℂ} (hz : z ∈ closure d.logSlab.dom) :
    1 ≤ z.re :=
  closure_minimal (fun (y : ℂ) hx ↦ (show 1 < y.re from hx).le) (isClosed_le continuous_const Complex.continuous_re) hz

lemma Core.logSlab_level_le (d : Core) {z : ℂ} (hz : z ∈ closure d.logSlab.dom) :
    d.logSlab.level z ≤ z.re := by
  rw [logSlab_level]
  exact sub_le_self _ (mul_nonneg d.pos.le
    (Real.log_nonneg ((d.logSlab_closure hz).trans (Complex.re_le_norm _))))

/-- A uniform positive lower bound on both the baseline distance and the
gain of each of the exponentially many cores at level `x`. -/
lemma Weights.contains_logSlab (w : Weights) {s : ℝ} (hs : 0 ≤ s)
    (h : (w.order:ℝ)*s < 1) :
    ∃ c > (0:ℝ), ∀ᶠ x : ℝ in atTop, ∀ i < idx s x, ∀ z ∈ w.base.logSlab.band x,
      z ∈ (w.core i).domain ∧ c*x ≤ (w.core i).gain z := by
  let c := (1-(w.order:ℝ)*s)/2
  have hc : 0 < c := half_pos (sub_pos.mpr h)
  let A := 1+w.base.L+(w.order:ℝ)*Real.log 2
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (A/c),
    eventually_ge_atTop ((A-w.base.κ*Real.log w.base.L)/c)] with x hx hA hB i hi z hz
  rw [div_le_iff₀ hc] at hA hB
  have hl := mul_le_mul_of_nonneg_left (idx_log (mul_nonneg hs hx.le) hi) (show (0:ℝ) ≤ w.order from w.order.prop)
  have hbase : w.base.L ≤ (w.core i).L :=
    le_add_of_nonneg_right (mul_nonneg w.order.prop
      (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg i))))
  have hj := mul_le_mul_of_nonneg_left (Real.log_le_log w.base.Lpos hbase) w.base.pos.le
  have hy : x-1 ≤ w.base.logSlab.level z := hz.2.1
  have hr : x-1 ≤ z.re := hy.trans (w.base.logSlab_level_le hz.1)
  rw [Core.logSlab_level] at hy
  have ht := mul_pos hc hx
  dsimp only [A,c] at hA hB ht
  have hL : (w.core i).L = w.base.L + (w.order:ℝ)*Real.log (i+1) := rfl
  have hg : c*x ≤ (w.core i).gain z := by
    change c*x ≤ z.re - (w.core i).L - w.base.κ*(Real.log ‖z‖ - Real.log (w.core i).L)
    dsimp only [c]
    linarith
  exact ⟨⟨by linarith,(mul_pos hc hx).trans_le hg⟩,hg⟩

namespace Presentation

universe u
variable {G : Grid} {w : Weights} {E : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  (p : Presentation G w E)

/-- Apply the cutoff to all summands and interchange the two finite sums. -/
lemma initial_bound {n : ℕ} {z : ℂ} {b C A y : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ C) (hy : 0 ≤ z.re)
    (hcut : ∀ i, ‖Ser.fromPoly G (w.core i) E (Ser.cut G (w.core i) E b (p.restriction i))‖
      ≤ C * ‖p.restriction i‖)
    (hlo : ∀ a < b, ‖∑ i ∈ Finset.range n, p.part a i‖ ≤ A)
    (hz : ∀ i < n, z ∈ (w.core i).domain ∧ y ≤ (w.core i).gain z) :
    ‖p.initial n z‖ ≤ (G.low b).card * A + ((1+C) * Real.exp (-b*y)) * p.cost := by
  let g := fun i ↦ eval z (Ser.cut G (w.core i) E b (p.restriction i)).val
  have hh : ‖∑ i ∈ Finset.range n, g i‖ ≤ (G.low b).card * A := by
    simp only [g,Ser.eval_cut]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum]
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    rw [norm_smul,norm_power]
    obtain ⟨ha',hab⟩ := Grid.mem_low.mp ha
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hlo a hab)
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (G.nonneg _ ha')) hy)
  have ht : ‖∑ i ∈ Finset.range n, (p.f i z - g i)‖ ≤ ((1+C)*Real.exp (-b*y)) * p.cost := by
    refine p.norm_sum_bound (by positivity) fun i hi ↦ ?_
    obtain ⟨hz,hgain⟩ := hz i (Finset.mem_range.mp hi)
    let d := w.core i
    let f := p.restriction i
    have h : p.f i z - g i = Ser.point G d E ⟨z,hz⟩ (Ser.tail G d E b f) := by
      rw [Ser.tail_apply,map_sub,Ser.point_fromPoly]
      exact congrArg (fun v ↦ v - g i) (p.onCore i ⟨z,hz⟩)
    rw [h]
    have hn : ‖Ser.tail G d E b f‖ ≤ (1+C)*(w.rate^i*p.bound i) := by
      rw [Ser.tail_apply]
      refine (norm_sub_le _ _).trans ?_
      have hm := (p.restriction_le i).trans (p.bound_le i)
      exact (add_le_add hm ((hcut i).trans (mul_le_mul_of_nonneg_left hm hc))).trans_eq (by ring)
    refine (Ser.decay_tail hb _ _).trans ?_
    rw [mul_right_comm (1+C)]
    exact mul_le_mul hn (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hgain (neg_nonpos.mpr hb)))
      (Real.exp_nonneg _) ((norm_nonneg _).trans hn)
  rw [Finset.sum_sub_distrib] at ht
  exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add hh ht)

/-- Flatness in the winding coordinate for the truncated sums. -/
theorem logSlab_flat (hz : ∀ a, p.coeff a = 0) {s : ℝ} (hs : 0 < s)
    (hs' : (w.order:ℝ)*s < 1) : w.base.logSlab.Flat w.base.logSlab.H (p.approx s) := by
  obtain ⟨c,hc,hC⟩ := w.contains_logSlab hs.le hs'
  intro B hB
  let b := (B+1)/c
  have hb : 0 ≤ b := by positivity
  have he : b*c = B+1 := div_mul_cancel₀ _ hc.ne'
  obtain ⟨D,hd,hD⟩ := Ser.cut_bound.{u} G (b := b) w.base.pos
  obtain ⟨A,ha,R,hr,hA⟩ := p.coeff_initial_bound hz hb
  filter_upwards [hC,idx_error hr (half_pos hs) (half_lt_self hs) (2*(G.low b).card*A),
    small_le_exp (half_pos hs) B 0,dominates_exp (show -(B+1) < -B by linarith) (2*(1+D)*p.cost)]
    with x hx hi hsmall hd' z hdom hlevel
  change ‖p.initial (idx s x) z‖ ≤ Real.exp (-B * w.base.logSlab.level z)
  rw [hlevel]
  have hband := w.base.logSlab.center_mem hdom hlevel
  have he' := p.initial_bound hb hd (zero_le_one.trans (w.base.logSlab_closure hband.1))
    (fun i ↦ hD (w.core i) le_rfl E _) (hA (idx s x)) (fun i hi ↦ hx i hi z hband)
  rw [← mul_assoc (-b),neg_mul,he] at he'
  rw [sub_zero] at hsmall
  rw [mul_div_assoc] at hi
  linarith

lemma initial_far (n : ℕ) (x : ℝ)
    (hc : ∀ i < n, w.base.logSlab.band x ⊆ (w.core i).domain)
    {A : ℝ} (ha : ‖∑ i ∈ Finset.range n, p.part 0 i‖ < A) :
    ∃ R, ∀ z ∈ w.base.logSlab.band x, R ≤ ‖z‖ → ‖p.initial n z‖ ≤ A := by
  let S := w.base.logSlab.band x
  let l := comap (fun T : S ↦ ‖T.val‖) atTop
  have hr : Tendsto (fun T : S ↦ T.val.re) l atTop := by
    rw [tendsto_atTop]
    intro B
    have hu : ∀ᶠ T : S in l, Real.exp ((B - x + 1)/w.base.κ) ≤ ‖T.val‖ :=
      tendsto_comap.eventually (eventually_ge_atTop _)
    filter_upwards [hu] with T hT
    have h := Real.log_le_log (Real.exp_pos _) hT
    rw [Real.log_exp, div_le_iff₀ w.base.pos] at h
    have hj : x - 1 ≤ w.base.logSlab.level T.val := T.property.2.1
    rw [Core.logSlab_level] at hj
    linarith
  have hlim (i : ℕ) (hi : i ∈ Finset.range n) :
      Tendsto (fun T : S ↦ p.f i T.val) l (𝓝 (p.part 0 i)) := by
    let Q : S → (w.core i).domain := fun T ↦ ⟨T.val,hc i (Finset.mem_range.mp hi) T.property⟩
    have h := Ser.tendsto_coeff_zero (p.restriction i) (T := Q) hr
    exact h.congr' (Eventually.of_forall fun T ↦ (p.onCore i (Q T)).symm)
  have he : ∀ᶠ T : S in l, ‖p.initial n T.val‖ ≤ A :=
    (tendsto_finsetSum _ hlim).norm.eventually (eventually_le_nhds ha)
  obtain ⟨R,hR⟩ := eventually_atTop.mp (eventually_comap.mp he)
  exact ⟨R,fun z hz h ↦ hR ‖z‖ h ⟨z,hz⟩ rfl⟩

lemma control_logSlab (hz : ∀ a, p.coeff a = 0) (hp : p.cost ≤ 1)
    {s q b : ℝ} (hq : 0 < q) (hqs : q < s) (hs' : (w.order:ℝ)*s < 1) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, w.base.logSlab.Control w.base.logSlab.H (p.approx s)
      id (small q) b x := by
  have hs := hq.trans hqs
  obtain ⟨c,_,hc⟩ := w.contains_logSlab hs.le hs'
  obtain ⟨A,_,R,hR,hr⟩ := p.coeff_initial_bound hz (b := 1) zero_le_one
  filter_upwards [hc,eventual_shift hc 1,idx_error hR hq hqs A,
    idx_error w.grows hq hqs p.cost,eventual_shift (dominates_linear hb 1 0) 1,
    eventually_gt_atTop 2] with x h₁ h₂ hm hn hg hx
  have hdom (z : ℂ) (hz : z ∈ w.base.logSlab.band x) (i : ℕ) (hi : i < idx s x) :
      z ∈ w.dom i := w.core_subset_dom i (h₁ i hi z hz).1
  refine ⟨fun z hz ↦ w.base.logSlab.diff z hz.1, fun z hz ↦ p.diff_initial (hdom z hz),
    ?_,fun z hz ↦ (p.norm_initial (hdom z hz)).trans hp,fun _ _ he ↦ he.le, ?_,?_,?_⟩
  · intro z hz
    exact hz.2.2.trans (by simpa using hg)
  · intro z hz hn'
    have he : x-1 ≤ z.re := hz.2.1.trans (w.base.logSlab_level_le hz.1)
    exact (hn' (show 1 < z.re by linarith)).elim
  · exact p.initial_far _ x (fun i hi z hz ↦ (h₁ i hi z hz).1)
      ((hr _ 0 zero_lt_one).trans_lt hm)
  · intro z hz hl
    refine (p.norm_initial_diff (idx_mono (by linarith)) ?_).trans hn.le
    intro i hi
    have he : z ∈ w.base.logSlab.band (x+1) :=
      ⟨subset_closure hz,by simpa using hl.1,hl.2.trans (le_add_of_nonneg_right zero_le_one)⟩
    exact w.core_subset_dom i (h₂ i hi z he).1

/-- Decay at every rate below the maximal shrinking order's reciprocal
on the whole winding slab. -/
theorem logSlab_small (hz : ∀ a, p.coeff a = 0) (hp : p.cost ≤ 1)
    {s r : ℝ} (hr : 0 < r) (hrs : r < s) (hs' : (w.order:ℝ)*s < 1) :
    ∀ᶠ x : ℝ in atTop, ∀ z ∈ w.base.logSlab.dom,
      w.base.logSlab.level z = x → ‖p.approx s x z‖ ≤ small r x := by
  obtain ⟨q,hrq,hqs⟩ := exists_between hrs
  obtain ⟨a,hra,haq⟩ := exists_between hrq
  let b := (q-a)/2
  have hb : 0 < b := half_pos (sub_pos.mpr haq)
  have h := w.base.logSlab.upgrade (c := 0) (hr.trans hrq) (hr.trans hra).le hr
    (show a+b < q by dsimp [b]; linarith) (by simpa using hra) (eventually_ge_atTop 0)
    (p.control_logSlab hz hp (hr.trans hrq) hqs hs' hb) (p.logSlab_flat hz (hr.trans hrs) hs') 1
  filter_upwards [h] with x hx z hdom he
  apply hx z hdom he
  change (w.base.logSlab.H z).re = x at he
  simp [he]

end Presentation
end Dulac.Recovery
