module

public import Dulac.Recovery.ExactDivision

@[expose] public section

/-!
# Trace at zero

On the logarithmic cover the trace is approached as `Re T → +∞`. No
restriction on the argument other than membership in the core is required.
-/

noncomputable section

open Filter Topology

namespace Dulac.Recovery

variable {ι : Type*} {l : Filter ι} {a : ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma power_tendsto_zero {T : ι → ℂ} (ha : 0 < a)
    (hT : Tendsto (fun i ↦ (T i).re) l atTop) :
    Tendsto (fun i ↦ power a (T i)) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [norm_power, Function.comp_def] using
    Real.tendsto_exp_atBot.comp (hT.const_mul_atTop_of_neg (neg_neg_of_pos ha))

lemma eval_tendsto_constant {T : ι → ℂ} (p : ℝ →₀ E) (hp : ∀ a ∈ p.support, 0 ≤ a)
    (hT : Tendsto (fun i ↦ (T i).re) l atTop) :
    Tendsto (fun i ↦ eval (T i) p) l (𝓝 (p 0)) := by
  have ha (a : ℝ) (h : a ∈ p.support) :
      Tendsto (fun i ↦ power a (T i) • p a) l (𝓝 (if a = 0 then p a else 0)) := by
    rcases (hp a h).eq_or_lt with rfl | h
    · simpa using (tendsto_const_nhds : Tendsto (fun _ : ι ↦ p 0) l (𝓝 _))
    · simpa [h.ne'] using (power_tendsto_zero h hT).smul_const (p a)
  have he : (∑ a ∈ p.support, if a = 0 then p a else 0) = p 0 := by
    by_cases h : 0 ∈ p.support
    · simp [h]
    · simp [h, Finsupp.notMem_support_iff.mp h]
  simpa only [eval_eq_sum, he] using tendsto_finsetSum p.support ha

namespace Ser

variable {G : Grid} {d : Core} [CompleteSpace E]

/-- Contractivity of the constant coefficient. -/
theorem norm_coeff_zero_le (f : Ser G d E) : ‖coeff G d E 0 f‖ ≤ ‖f‖ := by
  refine (dense G d E).induction_on f (isClosed_le (by fun_prop) continuous_norm) ?_
  intro p
  rw [coeff_fromPoly]
  have h := eval_tendsto_constant (T := fun x : ℝ ↦ (x : ℂ)) p.val
    (fun a ha ↦ G.nonneg a (p.property ha)) (l := atTop) tendsto_id
  exact le_of_tendsto h.norm ((eventually_gt_atTop d.L).mono fun x hx ↦
    norm_poly_le p (x : ℂ) (d.real_mem hx))

/-- The final uniform convergence assertion of Lemma 3.3. -/
theorem tendsto_coeff_zero (f : Ser G d E) {T : ι → d.domain}
    (hT : Tendsto (fun i ↦ (T i).val.re) l atTop) :
    Tendsto (fun i ↦ point G d E (T i) f) l (𝓝 (coeff G d E 0 f)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨p,hp⟩ := (dense G d E).exists_dist_lt f (show 0 < ε/3 by positivity)
  rw [dist_eq_norm] at hp
  let g := fromPoly G d E p
  have hl : Tendsto (fun i ↦ point G d E (T i) g) l (𝓝 (coeff G d E 0 g)) := by
    simp only [g, point_fromPoly, coeff_fromPoly]
    exact eval_tendsto_constant p.val (fun a ha ↦ G.nonneg a (p.property ha)) hT
  filter_upwards [Metric.tendsto_nhds.mp hl (ε/3) (by positivity)] with i hi
  have h₁ : dist (point G d E (T i) f) (point G d E (T i) g) < ε/3 := by
    rw [dist_eq_norm, ← map_sub]
    exact (norm_point_le _ _).trans_lt hp
  have h₂ : dist (coeff G d E 0 g) (coeff G d E 0 f) < ε/3 := by
    rw [dist_comm, dist_eq_norm, ← map_sub]
    exact (norm_coeff_zero_le _).trans_lt hp
  linarith [dist_triangle (point G d E (T i) f) (point G d E (T i) g) (coeff G d E 0 f),
    dist_triangle (point G d E (T i) g) (coeff G d E 0 g) (coeff G d E 0 f)]

end Ser
end Dulac.Recovery
