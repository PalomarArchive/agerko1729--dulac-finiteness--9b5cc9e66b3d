module

public import Dulac.Periodic.Variation
public import Dulac.Periodic.Monodromy

@[expose] public section

/-!
# An analytic average in imaginary time

Adjoining one scalar linear equation to the complexified saddle
realizes the weighted orbit average as an endpoint value of an
analytic flow. The real and imaginary fields commute.
-/

namespace Dulac.Periodic

open Filter Set Function
open scoped Topology

noncomputable section

abbrev State := Z × ℂ

def lifted (r : ℝ) (G : Z → Z) (p : State) : State :=
  (G p.1,p.1.2 - (r:ℂ)*p.2)

def imaginary (r : ℝ) (G : Z → Z) := Complex.I • lifted r G

variable {r T : ℝ} {G : Z → Z} {p : State} {u : Z × ℝ → State}

theorem lifted_analytic (r : ℝ) (hg : AnalyticAt ℂ G p.1) : AnalyticAt ℂ (lifted r G) p :=
  (hg.comp analyticAt_fst).prod
    ((analyticAt_snd.comp analyticAt_fst).sub (analyticAt_const.mul analyticAt_snd))

theorem imaginary_analytic (r : ℝ) (hg : AnalyticAt ℂ G p.1) : AnalyticAt ℝ (imaginary r G) p :=
  ((lifted_analytic r hg).const_smul (c := Complex.I)).restrictScalars

theorem lifted_derivative (r : ℝ) (hg : AnalyticAt ℂ G p.1) (v : State) :
    fderiv ℂ (lifted r G) p v = (fderiv ℂ G p.1 v.1,v.1.2 - (r:ℂ)*v.2) := by
  have hp := hasFDerivAt_id (𝕜 := ℂ) p
  have h := (hg.differentiableAt.hasFDerivAt.comp p hp.fst).prodMk
    (hp.fst.snd.sub (hp.snd.const_mul (r:ℂ)))
  exact congrArg (fun A : State →L[ℂ] State => A v) h.fderiv

theorem imaginary_derivative (r : ℝ) (hg : AnalyticAt ℂ G p.1) (v : State) :
    fderiv ℝ (imaginary r G) p v = Complex.I • fderiv ℂ (lifted r G) p v := by
  have h := ((lifted_analytic r hg).differentiableAt.hasFDerivAt.const_smul Complex.I).restrictScalars ℝ
  exact congrArg (fun A : State →L[ℝ] State => A v) h.fderiv

theorem commute (r : ℝ) (hg : AnalyticAt ℂ G p.1) :
    fderiv ℝ (lifted r G) p (imaginary r G p) = fderiv ℝ (imaginary r G) p (lifted r G p) := by
  rw [imaginary_derivative _ hg,((lifted_analytic r hg).differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact map_smul (fderiv ℂ (lifted r G) p) Complex.I (lifted r G p)

def Regular (r : ℝ) (G : Z → Z) (T : ℝ) (u : Z × ℝ → State) (z : Z) : Prop :=
  u (z,0) = (z,0) ∧ ∀ t ∈ Icc 0 T, AnalyticAt ℝ u (z,t) ∧
    HasDerivAt (fun s => u (z,s)) (imaginary r G (u (z,t))) t ∧ AnalyticAt ℂ G (u (z,t)).1

theorem exists_flow (r : ℝ) (hg : AnalyticAt ℂ G 0) (h₀ : G 0 = 0) (ht : 0 ≤ T) :
    ∃ u, (∀ t ∈ Icc 0 T, u (0,t) = 0) ∧ ∀ᶠ z in 𝓝 0, Regular r G T u z := by
  let H (q : ℝ × State) := imaginary r G q.2
  have hH : AnalyticAt ℝ H (0,0) := (imaginary_analytic r (p := 0) hg).comp_of_eq analyticAt_snd rfl
  have hz : H (0,0) = 0 := by simp [H,imaginary,lifted,h₀]
  have hr : ∀ t ∈ Icc 0 T, GermFlow.Solution H 0 (fun _ => 0) t :=
    fun t _ => ⟨hz.symm ▸ hasDerivAt_const t (0:State),hH⟩
  obtain ⟨f,U,hU,δ,hδ,href,hf⟩ := GermFlow.analytic_along (0:ℝ) ht hr
  let u := fun q : Z × ℝ => f ((0,(q.1,0)),q.2)
  have hzero : ∀ t ∈ Icc 0 T, u (0,t) = 0 := href
  have hu : ∀ᶠ z in 𝓝 (0:Z), u (z,0) = (z,0) ∧ ∀ t ∈ Icc 0 T, AnalyticAt ℝ u (z,t) ∧
      HasDerivAt (fun s => u (z,s)) (imaginary r G (u (z,t))) t := by
    have hi : ∀ᶠ z in 𝓝 (0:Z), (0,(z,0)) ∈ U :=
      (continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)) hU
    filter_upwards [hi] with z hz
    refine ⟨(hf _ hz).1,fun t ht => ?_⟩
    obtain ⟨ha,hd,_⟩ := (hf _ hz).2 t ⟨by linarith [ht.1],by linarith [ht.2]⟩
    exact ⟨ha.comp_of_eq ((analyticAt_const.prod (analyticAt_fst.prod analyticAt_const)).prod analyticAt_snd) rfl,hd⟩
  have ha : ∀ᶠ z in 𝓝 (0:Z), ∀ t ∈ Icc 0 T, AnalyticAt ℂ G (u (z,t)).1 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have h := (hu.self_of_nhds.2 t ht).1.continuousAt.fst.tendsto
    rw [hzero t ht] at h
    exact h.eventually hg.eventually_analyticAt
  refine ⟨u,hzero,?_⟩
  filter_upwards [hu,ha] with z hu ha
  exact ⟨hu.1,fun t ht => ⟨(hu.2 t ht).1,(hu.2 t ht).2,ha t ht⟩⟩

theorem closes_flow (h : Closes G T) (h₀ : ∀ t ∈ Icc 0 T, u (0,t) = 0)
    (hu : ∀ᶠ z in 𝓝 0, Regular r G T u z) : ∀ᶠ z in 𝓝 0, (u (z,T)).1 = z := by
  apply h (fun p => (u p).1)
  · exact fun t ht => ⟨congrArg Prod.fst (h₀ t ht),analyticAt_fst.comp (hu.self_of_nhds.2 t ht).1⟩
  filter_upwards [hu] with z hz
  exact ⟨congrArg Prod.fst hz.1,fun t ht =>
    (ContinuousLinearMap.fst ℝ Z ℂ).hasFDerivAt.comp_hasDerivAt t (hz.2 t ht).2.1⟩

end
end Dulac.Periodic
