module

public import Dulac.Dynamics.Passage
public import Dulac.Dynamics.LocalWords

@[expose] public section

/-!
# Nonvanishing derivative of passage between regular sections

Integration backwards recovers the initial point as an analytic
function of the terminal point and the flight time. If the endpoint
derivative vanished, the initial variation would be parallel to the
vector field. This is impossible for a transverse initial section.
-/

namespace Dulac.Surface

open Set Function Filter
open scoped Topology

variable {X : Plane → Plane} {σ : ℝ → Plane} {ψ : ℝ × ℝ → Plane} {τ : ℝ → ℝ} {r : ℝ}
  {U : Set Plane}

private def reverse (X : Plane → Plane) (p : ℝ × Plane) := -X p.2

private theorem reverse_solution (h : Travels X σ ψ τ r) (hX : AnalyticOnNhd ℝ X U)
    (hm : ∀ t ∈ Icc 0 (τ r), ψ (r,t) ∈ U) :
    ∀ t ∈ Icc 0 (τ r), GermFlow.Solution (reverse X) 0 (fun t => ψ (r,τ r-t)) t := by
  intro t ht
  have ht' : τ r-t ∈ Icc 0 (τ r) := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  refine ⟨?_,((hX _ (hm _ ht')).neg).comp_of_eq analyticAt_snd rfl⟩
  simpa only [comp_def,neg_one_smul,reverse] using
    (h.ode _ ht').scomp t ((hasDerivAt_id' t).const_sub (τ r))

theorem endpoint_derivative (hσ : TransverseArc X σ) (hU : IsOpen U) (hX : AnalyticOnNhd ℝ X U)
    (h : ∀ᶠ a in 𝓝 0, Travels X σ ψ τ a)
    (hm : ∀ t ∈ Icc 0 (τ 0), ψ (0,t) ∈ U) :
    deriv (fun a => ψ (a,τ a)) 0 ≠ 0 := by
  let e := fun a => ψ (a,τ a)
  have ht := h.self_of_nhds
  have he : AnalyticAt ℝ e 0 := ht.endpoint
  obtain ⟨f,W,hW,δ,hδ,href,hf⟩ := GermFlow.analytic_along (0:ℝ) ht.pos.le (reverse_solution ht hX hm)
  let k := fun a => ((0:ℝ),e a)
  have hk : AnalyticAt ℝ k 0 := analyticAt_const.prod he
  have hw : W ∈ 𝓝 (k 0) := by simpa only [sub_zero] using hW
  have h₀ := hf (k 0) (mem_of_mem_nhds hw)
  have hu : τ 0 ∈ Ioo (-δ) (τ 0 + δ) := ⟨(neg_neg_of_pos hδ).trans ht.pos,lt_add_of_pos_right _ hδ⟩
  obtain ⟨han,hsol,_⟩ := h₀.2 _ hu
  have hrec : (fun a => f (k a,τ a)) =ᶠ[𝓝 0] σ := by
    filter_upwards [h,ht.eventually_subset hU hm,hk.continuousAt hw,
      ht.time.continuousAt (Iio_mem_nhds hu.2)] with a ha hm' hw' htime
    have hstart : f (k a,0) = ψ (a,τ a-0) := by simpa only [sub_zero] using (hf _ hw').1
    have hsol' (t : ℝ) (hm : t ∈ Icc 0 (τ a)) :=
      ((hf _ hw').2 t ⟨(neg_neg_of_pos hδ).trans_le hm.1,hm.2.trans_lt htime⟩).2
    have heq := GermFlow.Solution.unique hsol' (reverse_solution ha hX hm') hstart
      (right_mem_Icc.mpr ha.pos.le)
    simpa only [sub_self,ha.start] using heq
  intro hz
  change deriv e 0 = 0 at hz
  let D := fderiv ℝ f (k 0,τ 0)
  have htime : D (0,1) = -X (σ 0) := by
    have hdm := han.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (τ 0)
      ((hasDerivAt_const _ (k 0)).prodMk (hasDerivAt_id' _)) rfl
    have heq : D (0,1) = -X (f (k 0,τ 0)) := hdm.unique hsol
    rw [show f (k 0,τ 0) = σ 0 from hrec.eq_of_nhds] at heq
    exact heq
  have hd : HasDerivAt k 0 0 :=
    (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (he.differentiableAt.hasDerivAt.congr_deriv hz)
  have hd' : HasDerivAt (fun a => f (k a,τ a)) (D (0,deriv τ 0)) 0 :=
    han.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (hd.prodMk ht.time.differentiableAt.hasDerivAt) rfl
  have hvec := (hd'.congr_of_eventuallyEq hrec.symm).deriv
  rw [show ((0:ℝ × Plane),deriv τ 0) = deriv τ 0 • (0,1) by simp,map_smul,htime] at hvec
  apply hσ.2
  rw [hvec]
  simp [det]
  ring

/-- A marked transverse section is an analytic parametrization
with an analytic coordinate and transverse defining height. -/
structure MarkedSection (X : Plane → Plane) (σ : ℝ → Plane) where
  arc : AnalyticAt ℝ σ 0
  height : Plane → ℝ
  coord : Plane → ℝ
  level : AnalyticAt ℝ height (σ 0)
  tr : fderiv ℝ height (σ 0) (X (σ 0)) ≠ 0
  chart : AnalyticAt ℝ coord (σ 0)
  zero : coord (σ 0) = 0
  covers : ∀ᶠ z in 𝓝 (σ 0), height z = height (σ 0) → σ (coord z) = z

theorem analytic_transition {η : ℝ → Plane} (hs : TransverseArc X σ) (hη : MarkedSection X η)
    (ho : IsOpen U) (hX : AnalyticOnNhd ℝ X U) (h : Runs X U (σ 0) (η 0)) :
    ∃ k : ℝ → ℝ, AnalyticAt ℝ k 0 ∧ k 0 = 0 ∧ deriv k 0 ≠ 0 ∧
      ∀ᶠ s in 𝓝 0, Runs X U (σ s) (η (k s)) := by
  obtain ⟨T,γ,hT,h₀,h₁,hd⟩ := h
  obtain ⟨ψ,τ,ht,he,hpass⟩ := analytic_passage hT (fun t ht => (hd t ht).1)
    (fun t ht => hX _ (hd t ht).2) hs.1 h₀.symm (g := hη.height)
    (by rw [h₁]; exact hη.level) (by rw [h₁]; exact hη.tr)
  have hm : ∀ t ∈ Icc 0 (τ 0), ψ (0,t) ∈ U := by
    rw [ht]
    exact fun t ht => (he t ht).symm ▸ (hd t ht).2
  let e := fun s => ψ (s,τ s)
  have he₀ : e 0 = η 0 := by simp only [e,ht,he T (right_mem_Icc.mpr hT.le),h₁]
  have hh := hpass.self_of_nhds.1
  have han : AnalyticAt ℝ e 0 := hh.endpoint
  let k := hη.coord ∘ e
  have hk : AnalyticAt ℝ k 0 := hη.chart.comp_of_eq han he₀
  have hk₀ : k 0 = 0 := (congrArg _ he₀).trans hη.zero
  have heq : η ∘ k =ᶠ[𝓝 0] e := by
    have hlim : Tendsto e (𝓝 0) (𝓝 (η 0)) := he₀ ▸ han.continuousAt.tendsto
    filter_upwards [hpass,hlim.eventually hη.covers] with s hs hrec
    exact hrec (hs.2.trans (congrArg _ h₁))
  have hn : deriv k 0 ≠ 0 := by
    intro hz
    have hv := hη.arc.differentiableAt.hasDerivAt.scomp_of_eq 0
      (hk.differentiableAt.hasDerivAt.congr_deriv hz) hk₀.symm
    have hzero : deriv e 0 = 0 := by simpa using (hv.congr_of_eventuallyEq heq.symm).deriv
    exact endpoint_derivative hs ho hX (hpass.mono fun _ h => h.1) hm hzero
  refine ⟨k,hk,hk₀,hn,?_⟩
  filter_upwards [hpass,hh.eventually_subset ho hm,heq] with s hs' hm' he
  exact ⟨τ s,fun t => ψ (s,t),hs'.1.pos,hs'.1.start,he.symm,fun t ht => ⟨hs'.1.ode _ ht,hm' _ ht⟩⟩

end Dulac.Surface
