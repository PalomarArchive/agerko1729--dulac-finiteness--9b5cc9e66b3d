module

public import Dulac.Saddle.AxisArcs

@[expose] public section

/-! # Classification of tails approaching a hyperbolic saddle -/

noncomputable section

open Set Filter Topology

namespace Dulac.Saddle.Coordinates
open Axis

variable {X : Point → Point} {o : Point} {ρ : ℝ} {U : Set Point}
  (C : Coordinates X o ρ U)

@[simp] lemma coord_zero : C.coord o = 0 := by
  have h := C.right 0 (by simp)
  simpa only [C.origin] using h

lemma tendsto_coord : Tendsto C.coord (𝓝 o) (𝓝 0) := by
  have ha := (C.analytic 0 (by simp)).2.1
  rw [C.origin] at ha
  simpa only [C.coord_zero] using ha.continuousAt.tendsto

lemma push_tail {γ : ℝ → Point} {k : ℝ → ℝ} (hlim : Tendsto γ atTop (𝓝 o))
    (h : ∀ᶠ t in atTop, HasDerivAt γ (k t • X (γ t)) t) :
    ∀ᶠ t in atTop, let z := C.coord (γ t)
      C.lift z = γ t ∧ ‖z‖ < 1 ∧
        HasDerivAt (C.coord ∘ γ) ((k t * C.speed z) • C.data.model ρ z) t := by
  have hh := (C.tendsto_coord.comp hlim).eventually (Metric.ball_mem_nhds 0 zero_lt_one)
  filter_upwards [hlim.eventually C.left,hh,h] with t he hb hd
  change dist (C.coord (γ t)) 0 < 1 at hb
  rw [dist_zero_right] at hb
  have hz : ‖C.coord (γ t)‖ < 2 := hb.trans (by norm_num)
  have ha := (C.analytic _ hz.le).2.1
  have hp := C.push hz
  rw [he] at ha hp
  have he' := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt t hd
  rw [map_smul,hp,smul_smul] at he'
  exact ⟨he,hb,he'⟩

/-- An eventually expanding component with limit zero must already vanish. -/
lemma expanding_zero {z : ℝ → ℝ} (hlim : Tendsto z atTop (𝓝 0))
    (he : ∀ᶠ t in atTop, ∃ c ≥ 0, HasDerivAt z (c*z t) t) :
    ∀ᶠ t in atTop, z t = 0 := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp he
  let f (t : ℝ) := z t * z t
  have hd (t : ℝ) (ht : T ≤ t) : DifferentiableAt ℝ f t ∧ 0 ≤ deriv f t := by
    obtain ⟨c,hc,h⟩ := hT t ht
    have hh : HasDerivAt f ((c*z t)*z t+z t*(c*z t)) t := h.mul h
    refine ⟨hh.differentiableAt,?_⟩
    rw [hh.deriv,show c*z t*z t+z t*(c*z t) = 2*c*(z t)^2 by ring]
    positivity
  have hm : MonotoneOn f (Ici T) :=
    monotoneOn_of_deriv_nonneg (convex_Ici T)
      (fun t ht ↦ (hd t ht).1.continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).1.differentiableWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).2)
  have hf : Tendsto f atTop (𝓝 0) := by simpa [f] using hlim.mul hlim
  filter_upwards [eventually_ge_atTop T] with t ht
  have h : f t ≤ 0 := ge_of_tendsto hf ((eventually_ge_atTop t).mono
    (fun u hu ↦ hm ht (ht.trans hu) hu))
  unfold f at h
  nlinarith

theorem incoming_tail {γ : ℝ → Point} {k : ℝ → ℝ} (hlim : Tendsto γ atTop (𝓝 o))
    (h : ∀ᶠ t in atTop, HasDerivAt γ (k t • X (γ t)) t) (hk : ∀ᶠ t in atTop, 0 ≤ k t) :
    ∀ᶠ t in atTop, (C.coord (γ t)).1 = 0 := by
  apply expanding_zero (fst_zero.comp (C.tendsto_coord.comp hlim))
  filter_upwards [C.push_tail hlim h,hk] with t ht hp
  refine ⟨k t * C.speed (C.coord (γ t)),mul_nonneg hp (C.pos _ (by linarith [ht.2.1])).le,?_⟩
  exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t ht.2.2

theorem outgoing_tail {γ : ℝ → Point} {k : ℝ → ℝ} (hlim : Tendsto γ atTop (𝓝 o))
    (h : ∀ᶠ t in atTop, HasDerivAt γ (k t • X (γ t)) t) (hk : ∀ᶠ t in atTop, k t ≤ 0) :
    ∀ᶠ t in atTop, (C.coord (γ t)).2 = 0 := by
  apply expanding_zero (snd_zero.comp (C.tendsto_coord.comp hlim))
  filter_upwards [C.push_tail hlim h,hk] with t ht hp
  let z := C.coord (γ t)
  have hz : ‖z‖ ≤ 2 := le_trans ht.2.1.le (by norm_num)
  have hf := C.factor_pos hz
  have hs := C.pos z hz
  have hr := C.ratio_pos
  have hn := neg_nonneg.mpr hp
  refine ⟨(-k t)*C.speed z*ρ*(1+C.data.perturb z.1 z.2),by positivity,?_⟩
  have hh := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t ht.2.2
  change HasDerivAt _ ((k t * C.speed z)*(-ρ*z.2*(1+C.data.perturb z.1 z.2))) t at hh
  rw [show (k t * C.speed z)*(-ρ*z.2*(1+C.data.perturb z.1 z.2)) =
    (-k t)*C.speed z*ρ*(1+C.data.perturb z.1 z.2)*z.2 by ring] at hh
  exact hh

end Dulac.Saddle.Coordinates
