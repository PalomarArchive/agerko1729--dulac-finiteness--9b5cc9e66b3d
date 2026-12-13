module

public import Dulac.Periodic.Extension
public import Dulac.Algebra.Identity

@[expose] public section

/-! # Continuing identities of germs and their directional derivatives -/

open Filter Set Function Dulac.Saddle Dulac.Saddle.Axis
open scoped Topology ContDiff

noncomputable section
namespace Dulac.Periodic

lemma identity {f g : Z → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (he : ∀ᶠ x in 𝓝 0, f (embed x) = g (embed x)) : f =ᶠ[𝓝 0] g := by
  let L : Algebra.CPoint 2 →L[ℂ] Z :=
    (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1)
  let M : Algebra.Point 2 →L[ℝ] Point :=
    (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1)
  let e := fun x : Z => ![x.1,x.2]
  have ht : Tendsto e (𝓝 0) (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    fin_cases i
    · exact continuous_fst.tendsto _
    · exact continuous_snd.tendsto _
  have hM : Tendsto M (𝓝 0) (𝓝 0) := by simpa using M.continuous.tendsto 0
  have h := (hf.sub hg).comp_of_eq (L.analyticAt 0) L.map_zero
  have hh : (f-g) ∘ L =ᶠ[𝓝 0] 0 := Algebra.eventuallyEq_zero_of_real h (by
    filter_upwards [hM.eventually he] with x hx
    rw [zero_add]
    exact sub_eq_zero.mpr hx)
  exact (ht.eventually hh).mono fun _ h => sub_eq_zero.mp h

lemma restrict_deriv {f : Point → ℝ} {g : Z → ℂ} (hf : AnalyticAt ℝ f 0)
    (hg : AnalyticAt ℂ g 0) (he : ∀ᶠ x in 𝓝 0, g (embed x) = f x) :
    ∀ᶠ x in 𝓝 0, ∀ v, fderiv ℂ g (embed x) (embed v) = (fderiv ℝ f x v : ℂ) := by
  have h : g ∘ emb =ᶠ[𝓝 0] Complex.ofRealCLM ∘ f := he
  filter_upwards [hf.eventually_analyticAt,emb0.eventually hg.eventually_analyticAt,
    h.eventuallyEq_nhds] with x hx hz he v
  have h₁ := ((hz.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp x emb.hasFDerivAt)
  have h₂ := Complex.ofRealCLM.hasFDerivAt.comp x hx.differentiableAt.hasFDerivAt
  exact congrArg (fun L : Point →L[ℝ] ℂ => L v) (h₁.unique (h₂.congr_of_eventuallyEq he))

lemma deriv_snd {C : Change} {g : Z → ℂ} (hg : AnalyticAt ℂ g 0)
    (he : ∀ᶠ x in 𝓝 0, g (embed x) = (C.f x).2) (v : Z) :
    fderiv ℂ g 0 v = v.2 := by
  have h := (restrict_deriv (analyticAt_snd.comp C.analytic) hg he).self_of_nhds
  have h' (v : Point) : fderiv ℂ g 0 (embed v) = v.2 := by
    have he := h v
    change fderiv ℂ g 0 _ = (fderiv ℝ (fun x => (C.f x).2) 0 v : ℂ) at he
    rwa [C.hd.snd.fderiv] at he
  have eqn : v = v.1 • embed (1,0) + v.2 • embed (0,1) := by ext <;> simp [embed]
  conv_lhs => rw [eqn]
  rw [map_add,map_smul,map_smul,h',h']
  simp

lemma no_axis {u : Point → ℝ} (ha : AnalyticAt ℝ u 0)
    (he : ∀ᶠ p : Point in 𝓝 0, p.1 ≠ 0 → u p = 1) : ∀ᶠ p in 𝓝 0, u p = 1 := by
  filter_upwards [he,he.eventually_nhds,ha.eventually_analyticAt] with p he he' hp
  by_cases h₀ : p.1 = 0
  · have ht : Tendsto (fun t => (t,p.2)) (𝓝[>] (0:ℝ)) (𝓝 p) := by
      rw [←h₀]
      exact (tendsto_id.mono_right nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
    have h : (fun t => u (t,p.2)) =ᶠ[𝓝[>] (0:ℝ)] fun _ => 1 := by
      filter_upwards [ht.eventually he',eventually_mem_nhdsWithin] with t he ht
      exact he ht.ne'
    exact tendsto_nhds_unique (hp.continuousAt.tendsto.comp ht) (tendsto_const_nhds.congr' h.symm)
  · exact he h₀

end Dulac.Periodic
