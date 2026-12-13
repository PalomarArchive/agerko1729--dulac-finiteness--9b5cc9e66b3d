module

public import Dulac.Algebra.SmallCost
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section

/-!
# Analytic functional calculus

After increasing only the lower bounds of the winding domains, the
ordinary Taylor series converges in weighted presentation cost. It
represents the actual composition throughout the common domain.
-/

noncomputable section

open Filter Topology
open scoped NNReal

namespace Dulac.Algebra

variable {n : ℕ}

namespace Family

variable {A : Region n} {G : Grids n} {r : ℝ}
  (hg : ∀ i, Generated (G i)) (hw : Real.pi / 2 < A.θ) (hr : 1 < r)

def const (z : ℂ) : Family A G r := pureTerm hw hr (zeroIndex hg) z ‖z‖ (by simp [zeroIndex])

@[simp] theorem cost_const (z : ℂ) : (const hg hw hr z).cost = ‖z‖ := cost_pureTerm _ _ _ _ _ _

@[simp] theorem value_const (z : ℂ) (T : CPoint n) : (const hg hw hr z).value T = z := by
  simp [const, value_pureTerm, zeroIndex]

variable (p : Family A G r)

def pow : ℕ → Family A G r
  | 0 => const hg p.wide p.grows 1
  | l + 1 => (pow l).product p hg

theorem cost_pow (l : ℕ) : (p.pow hg l).cost = p.cost ^ l := by
  induction l with
  | zero => simp [pow]
  | succ l ih => rw [pow, cost_product, ih, pow_succ]

theorem value_pow (l : ℕ) {T : CPoint n} (hT : T ∈ A.common) : (p.pow hg l).value T = p.value T ^ l := by
  induction l with
  | zero => simp [pow]
  | succ l ih => rw [pow, value_product _ _ _ hT, ih, pow_succ]

include hg in
theorem series (a : ℕ → ℂ) {ρ : ℝ} (hr : p.cost ≤ ρ) (hs : Summable (fun l => ‖a l‖ * ρ ^ l)) :
    ∃ q : Family A G r, q.cost ≤ ∑' l, ‖a l‖ * ρ ^ l ∧
      ∀ T ∈ A.common, HasSum (fun l => a l * p.value T ^ l) (q.value T) := by
  let f := fun l => (p.pow hg l).scale (a l)
  have h (l : ℕ) : (f l).cost ≤ ‖a l‖ * ρ ^ l := by
    rw [show (f l).cost = ‖a l‖ * (p.pow hg l).cost from cost_scale _ _, cost_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.cost_nonneg hr l) (norm_nonneg _)
  have hf := Summable.of_nonneg_of_le (fun l => (f l).cost_nonneg) h hs
  refine ⟨seriesSum f hf p.wide p.grows, ?_, fun T hT => ?_⟩
  · rw [cost_seriesSum]
    exact hf.tsum_le_tsum h hs
  rw [value_seriesSum _ _ _ _ hT]
  refine (hf.of_norm_bounded fun l => (f l).norm_value hT).hasSum.congr_fun fun l => ?_
  rw [show (f l).value T = a l * (p.pow hg l).value T from value_scale _ _ _, value_pow _ _ _ hT]

include hg in
theorem taylor {a : ℕ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hs : Summable (fun l => ‖a l‖ * ρ ^ l)) :
    ∀ᶠ k in atTop, ∃ q : Family (A.shrink k) G r,
      ∀ T ∈ (A.shrink k).common, ‖p.value T - p.full 0 0‖ < ρ ∧
        HasSum (fun l => a l * (p.value T - p.full 0 0) ^ l) (q.value T) := by
  filter_upwards [(p.cost_traceFamily_tendsto hg).eventually (gt_mem_nhds hρ)] with k hk
  obtain ⟨q, _, hq⟩ := (p.traceFamily hg k).series hg a hk.le hs
  refine ⟨q, fun T hT => ?_⟩
  rw [← p.value_traceFamily hg k ((A.shrink_refines k).common_subset hT)]
  exact ⟨((p.traceFamily hg k).norm_value hT).trans_lt hk, hq T hT⟩

include hg in
theorem analytic_comp {g : ℂ → ℂ} (h : AnalyticAt ℂ g (p.full 0 0)) :
    ∀ᶠ k in atTop, ∃ q : Family (A.shrink k) G r,
      ∀ T ∈ (A.shrink k).common, q.value T = g (p.value T) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨ρ, hρ, he⟩ := Metric.eventually_nhds_iff.mp (hasFPowerSeriesAt_iff.mp ha)
  have hh (z : ℂ) (hz : ‖z‖ ≤ ρ / 2) : HasSum (fun l => a.coeff l * z ^ l) (g (p.full 0 0 + z)) := by
    simpa [smul_eq_mul, mul_comm] using he (show dist z 0 < ρ by
      rw [dist_zero_right]; exact hz.trans_lt (half_lt_self hρ))
  have hn : ‖((ρ / 2 : ℝ) : ℂ)‖ = ρ / 2 := by rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hρ).le]
  have hs := (hh ((ρ / 2 : ℝ) : ℂ) hn.le).summable.norm
  simp only [norm_mul, norm_pow, hn] at hs
  filter_upwards [p.taylor hg (half_pos hρ) hs] with k hk
  obtain ⟨q, hq⟩ := hk
  refine ⟨q, fun T hT => ?_⟩
  obtain ⟨hb, hv⟩ := hq T hT
  simpa using hv.unique (hh _ hb.le)

end Family

namespace InChamber

variable {f : Point n → ℂ} (hf : InChamber f)

theorem constant_eq {z : ℂ} (h : Tendsto f (orthant n) (𝓝 z)) : hf.expansion 0 = z :=
  tendsto_nhds_unique hf.tendsto_constant h

include hf in
theorem analytic_comp {g : ℂ → ℂ} (hg : AnalyticAt ℂ g (hf.expansion 0)) : InChamber (g ∘ f) := by
  let D := hf.choose
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨A, r, p, hm, hv⟩ := hf.choose_spec d hd
  have ha := hm.admissible hd p.wide
  have he : hf.expansion 0 = p.full 0 0 := by rw [hf.expansion_eq p ha hv, p.full_const]
  obtain ⟨k, q, hq⟩ := (p.analytic_comp D.generated (he ▸ hg)).exists
  refine ⟨A.shrink k, r, q, hm.shrink k, ?_⟩
  filter_upwards [(A.shrink k).eventually_common ha, hv] with x hx he
  exact (hq _ hx).trans (congrArg g he)

theorem constant_analytic_comp {g : ℂ → ℂ} (hg : AnalyticAt ℂ g (hf.expansion 0)) :
    (hf.analytic_comp hg).expansion 0 = g (hf.expansion 0) :=
  (hf.analytic_comp hg).constant_eq (hg.continuousAt.tendsto.comp hf.tendsto_constant)

include hf in
theorem exp : InChamber (fun x => Complex.exp (f x)) :=
  hf.analytic_comp analyticAt_id.cexp

theorem inv (h : hf.expansion 0 ≠ 0) : InChamber (fun x => (f x)⁻¹) :=
  hf.analytic_comp (analyticAt_id.inv h)

theorem log (h : hf.expansion 0 ∈ Complex.slitPlane) : InChamber (fun x => Complex.log (f x)) :=
  hf.analytic_comp (analyticAt_clog h)

theorem unitPow (h : hf.expansion 0 ∈ Complex.slitPlane) (a : ℂ) :
    InChamber (fun x => Complex.exp (a * Complex.log (f x))) :=
  ((hf.log h).scale a).exp

end InChamber
end Dulac.Algebra
