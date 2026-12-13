module

/-
Copyright (C) 2026 by Alex Gerko. See docs/FourCycles-LICENSE.txt.
Adapted from FourCycles/GermFlow.lean in the H(2) project.
-/
public import Dulac.Flow.AnalyticCurve

@[expose] public section

/-!
# Analytic local flow for an analytic vector field

The parameter, initial state and time vary jointly. Analyticity
is required only at the specified parameter and initial state.
-/

open Filter Set
open scoped Topology ContDiff

namespace Dulac.GermFlow

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
abbrev Data (A E : Type*) := A × E

abbrev J := Icc (-1 : ℝ) 1
abbrev Curve (E : Type*) [TopologicalSpace E] := C(J, E)

private def clip : ℝ → J := projIcc (-1 : ℝ) 1 (by norm_num)
private theorem clip_eq {t : ℝ} (ht : t ∈ J) : clip t = ⟨t, ht⟩ :=
  projIcc_of_mem _ ht

private def run (u : (Curve E)) (s : ℝ) : E := u (clip s)

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem continuous_run (u : (Curve E)) : Continuous (run u) :=
  u.continuous.comp continuous_projIcc

private def primitiveL : (Curve E) →ₗ[ℝ] (Curve E) where
  toFun u := ⟨fun s => ∫ t in 0..(s : ℝ), run u t,
    (intervalIntegral.continuous_primitive (continuous_run u).intervalIntegrable 0).comp
      continuous_subtype_val⟩
  map_add' u v := by
    apply ContinuousMap.ext
    intro s
    exact intervalIntegral.integral_add ((continuous_run u).intervalIntegrable _ _)
      ((continuous_run v).intervalIntegrable _ _)
  map_smul' a u := by
    apply ContinuousMap.ext
    intro s
    exact intervalIntegral.integral_smul a (run u)

private def primitive : (Curve E) →L[ℝ] (Curve E) := primitiveL.mkContinuous 1 (by
  intro u
  rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg _)]
  intro s
  calc
    ‖primitiveL u s‖ ≤ ‖u‖ * |(s : ℝ) - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => u.norm_coe_le_norm (clip t))
    _ ≤ ‖u‖ := by
      rw [sub_zero]
      exact mul_le_of_le_one_right (norm_nonneg _) (abs_le.mpr s.property))


def constant : E →L[ℝ] (Curve E) := ContinuousLinearMap.const ℝ J

private def bundle : A × (Curve E) →L[ℝ] C(J,Data A E) :=
  ((ContinuousLinearMap.const ℝ J).comp ((ContinuousLinearMap.inl ℝ A E).comp
    (ContinuousLinearMap.fst ℝ A (Curve E)))) + (ContinuousLinearMap.compLeftContinuous ℝ J
      (ContinuousLinearMap.inr ℝ A E)).comp (ContinuousLinearMap.snd ℝ A (Curve E))

omit [CompleteSpace A] [CompleteSpace E] in
private theorem bundle_eq (q : A × (Curve E)) (s : J) : bundle q s = (q.1,q.2 s) := by
  change (q.1,0)+(0,q.2 s) = _
  simp

variable {F : Data A E → E} {d : Data A E}

structure Lift (F : Data A E → E) (d : Data A E) where
  g : A × (Curve E) → (Curve E)
  analytic : AnalyticAt ℝ g (d.1,constant d.2)
  ε : ℝ
  pos : 0 < ε
  eval : ∀ q ∈ Metric.ball (d.1,constant d.2) ε, ∀ s, g q s = F (q.1,q.2 s)

omit [CompleteSpace A] in
private theorem lift_of_analytic (hf : AnalyticAt ℝ F d) : Nonempty (Lift F d) := by
  obtain ⟨g,hg,he⟩ := AnalyticCurve.local_lift (X := J) hf
  have hx : bundle (d.1,constant d.2) = ContinuousMap.const J d := by
    apply ContinuousMap.ext; intro s
    rw [bundle_eq]; rfl
  rw [←hx] at hg he
  have h₁ := hg.comp (bundle.analyticAt (d.1,constant d.2))
  have h₂ := (bundle.continuous.tendsto (d.1,constant d.2)).eventually he
  obtain ⟨ε,hε,hu⟩ := Metric.eventually_nhds_iff.mp h₂
  exact ⟨⟨g ∘ bundle,h₁,ε,hε,fun q hq s => (hu hq s).trans (congrArg F (bundle_eq _ _))⟩⟩

namespace Lift
variable (L : Lift F d)

private def eqn (p : (Data A E × ℝ) × (Curve E)) : (Curve E) :=
  p.2 - (constant p.1.1.2 + p.1.2 • primitive (L.g (p.1.1.1,p.2)))

omit [CompleteSpace A] in
private theorem eqn_smooth : ContDiffAt ℝ ω L.eqn ((d,0),constant d.2) := by
  have he : ContDiffAt ℝ ω (fun p : (Data A E × ℝ) × (Curve E) => L.g (p.1.1.1,p.2)) ((d,0),constant d.2) :=
    (L.analytic.contDiffAt (n := ω)).comp ((d,0),constant d.2)
      (f := fun p : (Data A E × ℝ) × (Curve E) => (p.1.1.1,p.2)) (by fun_prop)
  exact contDiffAt_snd.sub ((constant.contDiff.contDiffAt.comp _ contDiffAt_fst.fst.snd).add
    (contDiffAt_fst.snd.smul (primitive.contDiff.contDiffAt.comp _ he)))

omit [CompleteSpace A] in
private theorem eqn_right :
    (fderiv ℝ L.eqn ((d,0),constant d.2) ∘L .inr ℝ (Data A E × ℝ) (Curve E)).IsInvertible := by
  let u := constant d.2
  have hf := (L.eqn_smooth.differentiableAt (by simp)).hasFDerivAt
  have hi : HasFDerivAt (fun v : (Curve E) => ((d, (0 : ℝ)), v))
      (.inr ℝ (Data A E × ℝ) (Curve E)) u :=
    (hasFDerivAt_const (d, (0 : ℝ)) u).prodMk (hasFDerivAt_id u)
  have hc := hf.comp u hi
  have hh : L.eqn ∘ (fun v : (Curve E) => ((d, (0 : ℝ)), v)) = fun v => v - constant d.2 := by
    funext v
    simp [eqn]
  rw [hh] at hc
  exact ⟨ContinuousLinearEquiv.refl ℝ (Curve E),
    ((hasFDerivAt_id u).sub_const (constant d.2)).unique hc⟩

private theorem analytic_arcs :
    ∃ ψ : Data A E × ℝ → (Curve E), ψ (d, 0) = constant d.2 ∧ AnalyticAt ℝ ψ (d, 0) ∧
      (∀ᶠ a in 𝓝 (d, 0), L.eqn (a, ψ a) = 0) ∧
      (∀ᶠ p in 𝓝 ((d, 0), constant d.2), L.eqn p = 0 → ψ p.1 = p.2) := by
  have hc : ContDiffAt ℝ ω L.eqn ((d, 0), constant d.2) := L.eqn_smooth
  have h₀ : L.eqn ((d, 0), constant d.2) = 0 := by simp [eqn]
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hi := L.eqn_right
  refine ⟨hc.implicitFunction hn hi, hc.implicitFunction_apply_self hn hi,
    (hc.contDiffAt_implicitFunction hn hi).analyticAt, ?_, ?_⟩
  · simpa only [h₀] using hc.eventually_apply_implicitFunction hn hi
  · filter_upwards [hc.eventually_apply_eq_iff_implicitFunction hn hi] with p hp h
    exact hp.mp (h.trans h₀.symm)


omit [CompleteSpace A] in
private theorem eqn_apply {p : Data A E} {h : ℝ} {u : (Curve E)} (hu : L.eqn ((p,h),u) = 0)
    (t : J) : u t = p.2 + h • ∫ s in 0..(t : ℝ), run (L.g (p.1,u)) s :=
  congrArg (fun v : (Curve E) => v t) (sub_eq_zero.mp hu)

private def scale (u : (Curve E)) (a : ℝ) : (Curve E) :=
  ⟨fun s => run u (a * s), (continuous_run u).comp (continuous_const.mul continuous_subtype_val)⟩

private theorem dist_scale (u : (Curve E)) (a : ℝ) (y : E) :
    dist (scale u a) (constant y) ≤ dist u (constant y) := by
  apply (ContinuousMap.dist_le dist_nonneg).mpr
  intro t
  exact (ContinuousMap.dist_le (f := u) (g := constant y) dist_nonneg).mp le_rfl (clip (a * t))


omit [CompleteSpace A] in
private theorem scale_solve {p : Data A E} {h : ℝ} {u : (Curve E)} (hu : L.eqn ((p,h),u) = 0)
    (hp : (p.1,u) ∈ Metric.ball (d.1,constant d.2) L.ε)
    {a : ℝ} (ha : a ∈ J) : L.eqn ((p,h*a),scale u a) = 0 := by
  have hp' : (p.1,scale u a) ∈ Metric.ball (d.1,constant d.2) L.ε := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff] at hp ⊢
    exact ⟨hp.1,(dist_scale _ _ _).trans_lt hp.2⟩
  apply sub_eq_zero.mpr
  apply ContinuousMap.ext
  intro t
  have ht : a * (t : ℝ) ∈ J :=
    abs_le.mp (by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ha)).trans (abs_le.mpr t.property))
  have hsub := ordConnected_Icc.uIcc_subset (show (0 : ℝ) ∈ J by norm_num [J]) t.property
  have he : (∫ s in 0..(t : ℝ), run (L.g (p.1,scale u a)) s) =
      ∫ s in 0..(t : ℝ), run (L.g (p.1,u)) (a*s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only [run]
    rw [L.eval _ hp',L.eval _ hp,clip_eq (hsub hs)]
    rfl
  change run u (a*t) = p.2 + (h*a) • ∫ s in 0..(t : ℝ), run (L.g (p.1,scale u a)) s
  rw [he,mul_smul,intervalIntegral.smul_integral_comp_mul_left (run (L.g (p.1,u))),mul_zero]
  rw [run,clip_eq ht]
  exact L.eqn_apply hu _

omit [CompleteSpace A] in
private theorem eqn_deriv {p : Data A E} {h : ℝ} {u : (Curve E)} (hu : L.eqn ((p,h),u) = 0)
    (hp : (p.1,u) ∈ Metric.ball (d.1,constant d.2) L.ε)
    {t : ℝ} (ht : t ∈ Ioo (-1) 1) : HasDerivAt (run u) (h • F (p.1,run u t)) t := by
  have hc := continuous_run (L.g (p.1,u))
  have he : run (L.g (p.1,u)) t = F (p.1,run u t) := L.eval _ hp _
  rw [←he]
  apply (((hc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_smul h).const_add p.2).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  rw [run, clip_eq (Ioo_subset_Icc_self hs)]
  exact L.eqn_apply hu _

end Lift
open Lift

/-- Analytic local flow in the parameters, initial condition and time,
with a single interval of existence for all sufficiently nearby data. -/
theorem analytic_local (hF : AnalyticAt ℝ F d) :
    ∃ f : Data A E × ℝ → E, ∃ U ∈ 𝓝 d, ∃ δ > (0 : ℝ), ∀ p ∈ U, f (p, 0) = p.2 ∧
      ∀ t ∈ Ioo (-δ) δ, AnalyticAt ℝ f (p, t) ∧
        HasDerivAt (fun s => f (p, s)) (F (p.1,f (p,t))) t := by
  obtain ⟨L⟩ := lift_of_analytic hF
  obtain ⟨ψ, h₀, han, he, hu⟩ := L.analytic_arcs
  let f : Data A E × ℝ → E := fun p => run (ψ p) 1
  have hf : AnalyticAt ℝ f (d, 0) :=
    ((ContinuousMap.evalCLM ℝ (M := E) (clip 1)).analyticAt (ψ (d, 0))).comp han
  obtain ⟨ε', hε', hu'⟩ := Metric.eventually_nhds_iff.mp hu
  let ε := min ε' L.ε
  have hε : 0 < ε := lt_min hε' L.pos
  have hb : ∀ᶠ p in 𝓝 (d, 0), dist (ψ p) (constant d.2) < ε := by
    rw [← h₀]
    exact han.continuousAt.tendsto.eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨η, hη, hh⟩ := Metric.eventually_nhds_iff.mp (hf.eventually_analyticAt.and (he.and hb))
  obtain ⟨δ, hd, hd'⟩ := exists_between (lt_min hε hη)
  refine ⟨f, Metric.ball d δ, Metric.ball_mem_nhds _ hd, δ, hd, ?_⟩
  intro p hp
  have hdist (t : ℝ) (ht : |t| ≤ δ) : dist (p, t) (d, 0) < min ε η := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero]
    exact ⟨lt_trans hp hd', ht.trans_lt hd'⟩
  let u := ψ (p, δ)
  obtain ⟨_, heδ, hsmall⟩ := hh (lt_of_lt_of_le (hdist δ (abs_of_pos hd).le) (min_le_right _ _))
  have harg : (p.1,u) ∈ Metric.ball (d.1,constant d.2) L.ε := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    have he : dist p.1 d.1 ≤ dist p d := by rw [Prod.dist_eq]; exact le_max_left _ _
    exact ⟨(he.trans_lt hp).trans_le (hd'.le.trans ((min_le_left _ _).trans (min_le_right _ _))),
      hsmall.trans_le (min_le_right _ _)⟩
  have hrep (t : ℝ) (ht : |t| ≤ δ) : f (p, t) = run u (t / δ) := by
    have hrat : t / δ ∈ J := by
      apply abs_le.mp
      rw [abs_div, abs_of_pos hd, div_le_one hd]
      exact ht
    have hsol := L.scale_solve heδ harg hrat
    rw [mul_div_cancel₀ _ hd.ne'] at hsol
    have hclose : dist ((p, t), scale u (t / δ)) ((d, 0), constant d.2) < ε := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_lt_of_le (hdist t ht) (min_le_left _ _), (dist_scale _ _ _).trans_lt hsmall⟩
    have hit := hu' (hclose.trans_le (min_le_left _ _)) hsol
    change ψ (p, t) = scale u (t / δ) at hit
    unfold f
    rw [hit, run, clip_eq (show (1 : ℝ) ∈ J by norm_num [J])]
    change run u (t / δ * 1) = _
    rw [mul_one]
  constructor
  · rw [hrep 0 (by simpa using hd.le), zero_div, run, clip_eq (show (0 : ℝ) ∈ J by norm_num [J])]
    simpa using L.eqn_apply heδ ⟨0, by norm_num [J]⟩
  · intro t ht
    have ht' : |t| ≤ δ := (abs_lt.mpr ht).le
    refine ⟨(hh (lt_of_lt_of_le (hdist t ht') (min_le_right _ _))).1, ?_⟩
    have ht'' : t / δ ∈ Ioo (-1) 1 := by
      apply abs_lt.mp
      rw [abs_div, abs_of_pos hd, div_lt_one hd]
      exact abs_lt.mpr ht
    have heq : (fun s => f (p, s)) =ᶠ[𝓝 t] (run u ∘ fun s => s / δ) :=
      (isOpen_Ioo.eventually_mem ht).mono (fun s hs => hrep s (abs_lt.mpr hs).le)
    have hder := (L.eqn_deriv heδ harg ht'').scomp t ((hasDerivAt_id t).div_const δ)
    rw [smul_smul, div_mul_cancel₀ _ hd.ne', one_smul] at hder
    rw [hrep t ht']
    exact hder.congr_of_eventuallyEq heq

end
end Dulac.GermFlow

