module

public import Dulac.SaddleNode.Order

@[expose] public section

/-! # Isolation prevents an infinite sequence of analytic divisions -/

open Filter Set Function Dulac.Saddle Dulac.Saddle.Axis
open scoped Topology ContDiff

noncomputable section
namespace Dulac.SaddleNode

variable {F : Point → Point} {l : ℝ}

theorem Semi.bound (h : Semi F l) : ∃ s : ℕ, ¬ Nonempty (Order F (s+2)) := by
  obtain ⟨q,hq,hq₀,hqe⟩ := h.nullcline
  have hqt : Tendsto q (𝓝 0) (𝓝 0) := by simpa [hq₀] using hq.continuousAt.tendsto
  let f := fun t => (F (q t)).1
  have hf : AnalyticAt ℝ f 0 := analyticAt_fst.comp (h.analytic.comp_of_eq hq hq₀)
  have hn : ¬ ∀ᶠ t in 𝓝 (0:ℝ), f t = 0 := by
    intro hz
    have he : ∀ᶠ t in 𝓝 (0:ℝ), t = 0 := by
      filter_upwards [hqt.eventually h.isolated,hqe,hz] with t hi he hz
      rw [← he.1,hi (Prod.ext hz he.2)]
      rfl
    obtain ⟨t,ht,hz⟩ := (eventually_mem_nhdsWithin.and (he.filter_mono nhdsWithin_le_nhds) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioi 0 ∧ t = 0).exists
    exact (ne_of_gt ht) hz
  obtain ⟨s,V,hV,hv,he⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hn
  refine ⟨s,?_⟩
  rintro ⟨o⟩
  let p := o.C.f ∘ q
  have hp : AnalyticAt ℝ p 0 := o.C.analytic.comp_of_eq hq hq₀
  have hp₀ : p 0 = 0 := by simp [p,hq₀,o.C.zero]
  obtain ⟨a,ha,_,hae⟩ := split (analyticAt_fst.comp hp) (by simp [hp₀])
  let b := fun t => (fderiv ℝ o.C.f (q t) (1,0)).1
  have hb : ContinuousAt b 0 :=
    ((o.C.analytic.fderiv.comp_of_eq hq hq₀).continuousAt.clm_apply continuousAt_const).fst
  have hb₀ : b 0 = 1 := by simp [b,hq₀,o.C.hd.fderiv]
  have hne : ∀ᶠ t in 𝓝 (0:ℝ),
      V t * b t ≠ t^2 * a t^(s+2) * o.W (p t) := by
    have hL : ContinuousAt (fun t => V t * b t) 0 := hV.continuousAt.mul hb
    have hR : ContinuousAt (fun t => t^2 * a t^(s+2) * o.W (p t)) 0 :=
      ((continuousAt_id.pow 2).mul (ha.continuousAt.pow _)).mul
        (o.analytic.comp_of_eq hp hp₀).continuousAt
    have hd := (hL.sub hR).eventually_ne (y := 0) (by simpa [hb₀] using hv)
    exact hd.mono (fun _ ht => sub_ne_zero.mp ht)
  have hall : ∀ᶠ t in 𝓝 (0:ℝ), t ≠ 0 → False := by
    filter_upwards [he,hqe,hae,hqt.eventually (o.C.push_eq F),
      (o.C.tendsto.comp hqt).eventually o.eqn,hne] with t hv' hq' ha' hu hw hn ht
    have hv'' : F (q t) = (t^s * V t) • ((1,0):Point) := by
      apply Prod.ext
      · simpa [f] using hv'
      · simpa using hq'.2
    rw [hv'',map_smul] at hu
    have he' := (congrArg Prod.fst hu).trans hw
    change t^s * V t * b t = (p t).1^(s+2) * o.W (p t) at he'
    change (p t).1 = t * a t at ha'
    rw [ha',mul_pow,pow_add] at he'
    apply hn
    apply mul_left_cancel₀ (pow_ne_zero s ht)
    simpa only [mul_assoc] using he'
  obtain ⟨t,ht,hf⟩ := (eventually_mem_nhdsWithin.and (hall.filter_mono nhdsWithin_le_nhds) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioi 0 ∧ (t ≠ 0 → False)).exists
  exact hf (ne_of_gt ht)

end Dulac.SaddleNode
