module

/-
Copyright (C) 2026 by Alex Gerko. See docs/FourCycles-LICENSE.txt.
The implicit event time is adapted from FourCycles/AnalyticRay.lean.
-/
public import Dulac.Flow.GermAlong
public import Dulac.Dynamics.ClosedSegment

@[expose] public section

/-!
# Analytic transition along a finite regular arc

Given a reference trajectory and a transverse analytic level set at
its end, perturbing the initial point analytically gives analytic
dependence of both a hitting time and the endpoint. No minimal-time
condition is imposed.
-/

namespace Dulac

open Set Function Filter
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An analytic trajectory family along the interval from zero to
`τ r`. The parameter and the elapsed time are joint variables. -/
structure Travels (X : E → E) (σ : ℝ → E) (ψ : ℝ × ℝ → E) (τ : ℝ → ℝ) (r : ℝ) : Prop where
  pos : 0 < τ r
  time : AnalyticAt ℝ τ r
  start : ψ (r,0) = σ r
  analytic : ∀ t ∈ Icc 0 (τ r), AnalyticAt ℝ ψ (r,t)
  ode : ∀ t ∈ Icc 0 (τ r), HasDerivAt (fun s => ψ (r,s)) (X (ψ (r,t))) t

variable {X : E → E} {σ : ℝ → E} {ψ : ℝ × ℝ → E} {τ : ℝ → ℝ} {r : ℝ}

theorem Travels.endpoint (h : Travels X σ ψ τ r) :
    AnalyticAt ℝ (fun a => ψ (a,τ a)) r :=
  (h.analytic _ (right_mem_Icc.mpr h.pos.le)).comp_of_eq (analyticAt_id.prod h.time) rfl

theorem Travels.mem (h : Travels X σ ψ τ r) (hX : LocallyLipschitz X)
    {C : Set E} (hC : OrbitInvariant X C) (hx : σ r ∈ C) :
    ∀ t ∈ Icc 0 (τ r), ψ (r,t) ∈ C :=
  hC.mem_Icc hX h.ode (h.start.symm ▸ hx)

theorem Travels.closed (h : Travels X σ ψ τ r)
    (he : ψ (r, τ r) = σ r) (hn : X (σ r) ≠ 0) :
    IsPeriodicOrbit X ((fun t => ψ (r,t)) '' Ico 0 (τ r)) :=
  periodicOrbit_of_closed h.pos (he.trans h.start.symm) h.ode (h.start.symm ▸ hn)

/-- Nearby arcs remain inside any prescribed open neighbourhood of
the reference arc, even when the terminal time varies. -/
theorem Travels.eventually_subset (h : Travels X σ ψ τ r) {U : Set E} (ho : IsOpen U)
    (hm : ∀ t ∈ Icc 0 (τ r), ψ (r,t) ∈ U) :
    ∀ᶠ a in 𝓝 r, ∀ t ∈ Icc 0 (τ a), ψ (a,t) ∈ U := by
  have he : ∀ᶠ a in 𝓝 r, ∀ b ∈ Icc (0 : ℝ) 1, ψ (a, b * τ a) ∈ U := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro b hb
    have hb' : b * τ r ∈ Icc 0 (τ r) :=
      ⟨mul_nonneg hb.1 h.pos.le, mul_le_of_le_one_left h.pos.le hb.2⟩
    have hh : ContinuousAt (fun p : ℝ × ℝ => (p.1, p.2 * τ p.1)) (r,b) :=
      continuousAt_fst.prodMk (continuousAt_snd.mul (h.time.continuousAt.comp continuousAt_fst))
    exact ((h.analytic _ hb').continuousAt.comp_of_eq hh rfl) (ho.mem_nhds (hm _ hb'))
  filter_upwards [he, h.time.continuousAt (Ioi_mem_nhds h.pos)] with a ha hp
  intro t ht
  change 0 < τ a at hp
  have ht' : t / τ a ∈ Icc 0 1 := ⟨div_nonneg ht.1 hp.le, (div_le_one hp).mpr ht.2⟩
  simpa only [div_mul_cancel₀ _ hp.ne'] using ha _ ht'

theorem analytic_event [CompleteSpace E] {f : E × ℝ → ℝ} {a : E} {t : ℝ}
    (hf : AnalyticAt ℝ f (a, t)) (hd : deriv (fun s => f (a, s)) t ≠ 0) :
    ∃ τ : E → ℝ, τ a = t ∧ AnalyticAt ℝ τ a ∧
      (∀ᶠ b in 𝓝 a, f (b, τ b) = f (a, t)) ∧
      (∀ᶠ p in 𝓝 (a, t), f p = f (a, t) ↔ τ p.1 = p.2) := by
  have hc := hf.contDiffAt (n := ω)
  have hh : HasDerivAt (fun s => f (a, s)) (fderiv ℝ f (a, t) (0, 1)) t :=
    hf.differentiableAt.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t a).prodMk (hasDerivAt_id t))
  rw [hh.deriv] at hd
  have hi : (fderiv ℝ f (a, t) ∘L .inr ℝ E ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hd), ?_⟩
    ext
    simp
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  exact ⟨hc.implicitFunction hn hi, hc.implicitFunction_apply_self hn hi,
    (hc.contDiffAt_implicitFunction hn hi).analyticAt, hc.eventually_apply_implicitFunction hn hi,
    hc.eventually_apply_eq_iff_implicitFunction hn hi⟩

variable [CompleteSpace E]

/-- Analytic passage between an initial arc and a final level set. -/
theorem analytic_passage {γ : ℝ → E} {T : ℝ} (hT : 0 < T)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt γ (X (γ t)) t)
    (hX : ∀ t ∈ Icc 0 T, AnalyticAt ℝ X (γ t))
    (hσ : AnalyticAt ℝ σ r) (he : σ r = γ 0) {g : E → ℝ}
    (hg : AnalyticAt ℝ g (γ T)) (htr : fderiv ℝ g (γ T) (X (γ T)) ≠ 0) :
    ∃ (ψ : ℝ × ℝ → E) (τ : ℝ → ℝ), τ r = T ∧
      (∀ t ∈ Icc 0 T, ψ (r,t) = γ t) ∧
      ∀ᶠ a in 𝓝 r, Travels X σ ψ τ a ∧ g (ψ (a,τ a)) = g (γ T) := by
  let F (p : ℝ × E) := X p.2
  have hγ : ∀ t ∈ Icc 0 T, GermFlow.Solution F 0 γ t :=
    fun t ht => ⟨hd t ht, (hX t ht).comp_of_eq analyticAt_snd rfl⟩
  obtain ⟨f, U, hU, δ, hδ, href, hf⟩ := GermFlow.analytic_along (0 : ℝ) hT.le hγ
  let ψ (p : ℝ × ℝ) := f ((0, σ p.1),p.2)
  have hbase (t : ℝ) (ht : t ∈ Icc 0 T) : ψ (r,t) = γ t := by
    simpa only [ψ, he] using href t ht
  have hU' : ∀ᶠ a in 𝓝 r, (0, σ a) ∈ U :=
    (continuousAt_const.prodMk hσ.continuousAt) (show U ∈ 𝓝 (0, σ r) from he.symm ▸ hU)
  have hall : ∀ᶠ a in 𝓝 r, ψ (a,0) = σ a ∧ ∀ t ∈ Ioo (-δ) (T + δ),
      AnalyticAt ℝ ψ (a,t) ∧ HasDerivAt (fun s => ψ (a,s)) (X (ψ (a,t))) t := by
    filter_upwards [hU', hσ.eventually_analyticAt] with a ha hσ'
    refine ⟨(hf _ ha).1, fun t ht => ?_⟩
    obtain ⟨han, hsol, _⟩ := (hf _ ha).2 t ht
    exact ⟨han.comp_of_eq ((analyticAt_const.prod (hσ'.comp_of_eq analyticAt_fst rfl)).prod analyticAt_snd) rfl, hsol⟩
  have hT' : T ∈ Ioo (-δ) (T + δ) := by constructor <;> linarith
  obtain ⟨han, hsol⟩ := hall.self_of_nhds.2 T hT'
  have hfinal := hbase T (right_mem_Icc.mpr hT.le)
  rw [← hfinal] at hg htr
  have hder : deriv (fun s => g (ψ (r,s))) T ≠ 0 := by
    rw [show deriv (fun s => g (ψ (r,s))) T = _ from
      (hg.differentiableAt.hasFDerivAt.comp_hasDerivAt T hsol).deriv]
    exact htr
  obtain ⟨τ, heτ, hτ, hev, _⟩ := analytic_event (hg.comp han) hder
  refine ⟨ψ, τ, heτ, hbase, ?_⟩
  have ht : ∀ᶠ a in 𝓝 r, τ a ∈ Ioo 0 (T + δ) :=
    hτ.continuousAt (isOpen_Ioo.mem_nhds (heτ.symm ▸ ⟨hT, hT'.2⟩))
  filter_upwards [hall, ht, hev, hτ.eventually_analyticAt] with a ha ht' hev' haτ
  have hs : Icc 0 (τ a) ⊆ Ioo (-δ) (T + δ) :=
    fun _ h => ⟨(neg_neg_of_pos hδ).trans_le h.1, h.2.trans_lt ht'.2⟩
  exact ⟨⟨ht'.1, haτ, ha.1, fun t h => (ha.2 t (hs h)).1, fun t h => (ha.2 t (hs h)).2⟩,
    hev'.trans (congrArg g hfinal)⟩

end Dulac
