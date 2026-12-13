module

public import Dulac.Saddle.Axis
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

/-!
# Analytic arcs solving the Briot–Bouquet integral equation

For the equation `x z' + γ z = x g(x,z)` we use the operator
`v ↦ (t ↦ x*t * ∫ u in 0..1, u^γ * g(u*t*x,v(u*t)))` on continuous
arcs. Its derivative in the arc variable vanishes at `x = 0`.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Dulac.Saddle.Briot
open Axis

abbrev Arc := C(J,ℝ)

lemma unit_mul {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) : a*b ∈ J :=
  ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩

lemma norm_scale {u : ℝ} (hu : u ∈ J) (x : ℝ) : ‖u*x‖ ≤ ‖x‖ := by
  rw [norm_mul,Real.norm_of_nonneg hu.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hu.2

lemma uniform_interval {P : ℝ → Prop} (hp : ∀ᶠ x in 𝓝 (0:ℝ), P x) :
    ∀ᶠ x in 𝓝 (0:ℝ), ∀ u ∈ J, P (u*x) := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp hp
  refine Metric.eventually_nhds_iff.mpr ⟨r,hr,fun x hx u hu ↦ h ?_⟩
  rw [dist_zero_right] at hx ⊢
  exact (norm_scale hu x).trans_lt hx

def restrict (v : Arc) (s : ℝ) : Arc :=
  ⟨fun t ↦ run v (t*s), (continuous_run v).comp (continuous_subtype_val.mul continuous_const)⟩

lemma norm_restrict (v : Arc) (s : ℝ) : ‖restrict v s‖ ≤ ‖v‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  exact fun u ↦ v.norm_coe_le_norm _

def bundleL : ℝ × Arc →ₗ[ℝ] C(J,Point) where
  toFun p := ⟨fun t ↦ (t*p.1,p.2 t),by fun_prop⟩
  map_add' x y := by ext t <;> simp [mul_add]
  map_smul' c x := by ext t <;> simp [mul_left_comm]

def bundle : ℝ × Arc →L[ℝ] C(J,Point) := bundleL.mkContinuous 1 fun p ↦ by
  rw [one_mul,ContinuousMap.norm_le _ (norm_nonneg _)]
  intro t
  exact max_le_max (norm_scale t.property _) (p.2.norm_coe_le_norm t)

variable {γ : ℝ} (hγ : 0 ≤ γ)

def kern (γ : ℝ) (v : Arc) (t u : ℝ) := u^γ * run v (u*t)

include hγ in
lemma continuous_kern (v : Arc) (t : ℝ) : Continuous (kern γ v t) :=
  (Real.continuous_rpow_const hγ).mul ((continuous_run v).comp
    (continuous_id.mul continuous_const))

def hardyL : Arc →ₗ[ℝ] Arc where
  toFun v := ⟨fun t ↦ t * ∫ u in 0..1, kern γ v t u,by
    have hc : Continuous (kern γ v).uncurry :=
      ((Real.continuous_rpow_const hγ).comp continuous_snd).mul
        ((continuous_run v).comp (continuous_snd.mul continuous_fst))
    exact continuous_subtype_val.mul
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1).comp
        continuous_subtype_val)⟩
  map_add' v w := by
    ext t
    change t.val * (∫ u in 0..1, kern γ (v+w) t u) = _
    have he : kern γ (v+w) t = fun u ↦ kern γ v t u + kern γ w t u := by
      funext u; exact mul_add _ _ _
    rw [he,intervalIntegral.integral_add ((continuous_kern hγ v t).intervalIntegrable _ _)
      ((continuous_kern hγ w t).intervalIntegrable _ _),mul_add]
    rfl
  map_smul' a v := by
    ext t
    change t.val * (∫ u in 0..1, kern γ (a • v) t u) = _
    have he : kern γ (a • v) t = fun u ↦ a * kern γ v t u := by
      funext u; exact mul_left_comm _ _ _
    rw [he,intervalIntegral.integral_const_mul,mul_left_comm]
    rfl

def hardy : Arc →L[ℝ] Arc := (hardyL hγ).mkContinuous 1 fun v ↦ by
  rw [one_mul,ContinuousMap.norm_le _ (norm_nonneg _)]
  intro t
  change ‖t.val * ∫ u in 0..1, kern γ v t u‖ ≤ ‖v‖
  refine (norm_scale t.property _).trans ?_
  have hb (u : ℝ) (hu : u ∈ uIoc 0 1) : ‖kern γ v t u‖ ≤ ‖v‖ := by
    rw [uIoc_of_le zero_le_one] at hu
    exact (norm_scale ⟨Real.rpow_nonneg hu.1.le _,Real.rpow_le_one hu.1.le hu.2 hγ⟩ _).trans
      (v.norm_coe_le_norm _)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hb

def eqn (G : ℝ × Arc → Arc) (p : ℝ × Arc) : Arc := p.2 - p.1 • hardy hγ (G p)

lemma analytic_arcs {G : ℝ × Arc → Arc} (hg : AnalyticAt ℝ G (0,0)) :
    ∃ ψ : ℝ → Arc, ψ 0 = 0 ∧ AnalyticAt ℝ ψ 0 ∧
      (∀ᶠ x in 𝓝 0, eqn hγ G (x,ψ x) = 0) ∧
      (∀ᶠ p in 𝓝 (0,0), eqn hγ G p = 0 → ψ p.1 = p.2) := by
  have hc : ContDiffAt ℝ ω (eqn hγ G) (0,0) :=
    contDiffAt_snd.sub (contDiffAt_fst.smul
      ((hardy hγ).contDiff.contDiffAt.comp _ hg.contDiffAt))
  have hi : (fderiv ℝ (eqn hγ G) (0,0) ∘L .inr ℝ ℝ Arc).IsInvertible := by
    have hf := (hc.differentiableAt (by simp)).hasFDerivAt
    have hd : HasFDerivAt (fun v : Arc ↦ ((0:ℝ), v)) (.inr ℝ ℝ Arc) 0 :=
      (hasFDerivAt_const (0:ℝ) (0:Arc)).prodMk (hasFDerivAt_id _)
    have hh := hf.comp 0 hd
    rw [show eqn hγ G ∘ (fun v : Arc ↦ ((0:ℝ), v)) = id by funext v; simp [eqn]] at hh
    exact ⟨ContinuousLinearEquiv.refl ℝ Arc,(hasFDerivAt_id (0:Arc)).unique hh⟩
  have h₀ : eqn hγ G (0,0) = 0 := by simp [eqn]
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨hc.implicitFunction hn hi, hc.implicitFunction_apply_self hn hi,
    (hc.contDiffAt_implicitFunction hn hi).analyticAt, ?_, ?_⟩
  · simpa only [h₀] using hc.eventually_apply_implicitFunction hn hi
  · filter_upwards [hc.eventually_apply_eq_iff_implicitFunction hn hi] with p hp h
    exact hp.mp (h.trans h₀.symm)

lemma restrict_eqn {G : ℝ × Arc → Arc} {x s : ℝ} {v : Arc} (hs : s ∈ J)
    (h : eqn hγ G (x,v) = 0) (he : G (s*x,restrict v s) = restrict (G (x,v)) s) :
    eqn hγ G (s*x,restrict v s) = 0 := by
  change restrict v s - (s*x) • hardy hγ (G (s*x,restrict v s)) = 0
  rw [sub_eq_zero,he]
  ext t
  have hh := congrArg (fun w : Arc ↦ w (clip (t*s))) (sub_eq_zero.mp h)
  change run v (t*s) = x * ((clip (t*s)).val * ∫ u in 0..1,
    kern γ (G (x,v)) (clip (t*s)) u) at hh
  rw [clip_val (unit_mul t.property hs)] at hh
  have hi : (∫ u in 0..1, kern γ (G (x,v)) (t*s) u) =
      ∫ u in 0..1, kern γ (restrict (G (x,v)) s) t u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    change u^γ * run (G (x,v)) (u*(t*s)) =
      u^γ * run (G (x,v)) ((clip (u*t)).val*s)
    rw [clip_val (unit_mul hu t.property),mul_assoc]
  change run v (t*s) = (s*x) * (t * ∫ u in 0..1, kern γ (restrict (G (x,v)) s) t u)
  rw [hh,hi]
  ring

include hγ in
/-- Restricting an arc gives the arc with proportionally scaled input. -/
lemma coherent_arcs {g : Point → ℝ} (hg : AnalyticAt ℝ g 0) :
    ∃ z : ℝ → ℝ, z 0 = 0 ∧ AnalyticAt ℝ z 0 ∧
      ∀ᶠ x in 𝓝 0, ∃ w : Arc, (∀ t ∈ J, run w t = g (t*x,z (t*x))) ∧
        ∀ t ∈ J, z (t*x) = x * (t * ∫ u in 0..1, kern γ w t u) := by
  obtain ⟨G',hG',he'⟩ := AnalyticCurve.local_lift (X := J) hg
  have h₀ : bundle (0,0) = ContinuousMap.const J 0 := by
    change bundle 0 = _; rw [map_zero]; rfl
  rw [←h₀] at hG' he'
  let G := G' ∘ bundle
  have hG : AnalyticAt ℝ G (0,0) := hG'.comp (bundle.analyticAt _)
  have he : ∀ᶠ p in 𝓝 ((0,0):ℝ × Arc), ∀ t : J, G p t = g (t*p.1,p.2 t) :=
    (bundle.continuous.tendsto (0,0)).eventually he'
  obtain ⟨ψ,hψ₀,hψ,hq,hu⟩ := analytic_arcs hγ hG
  let z (x : ℝ) := ψ x (clip 1)
  have hz : AnalyticAt ℝ z 0 :=
    ((ContinuousMap.evalCLM ℝ (M := ℝ) (clip 1)).analyticAt _).comp hψ
  refine ⟨z,by simp [z,hψ₀],hz,?_⟩
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp (he.and hu)
  have hb : ∀ᶠ x in 𝓝 (0:ℝ), ‖(x,ψ x)‖ < r := by
    apply (continuousAt_id.prodMk hψ.continuousAt).norm.eventually_lt continuousAt_const
    simpa [hψ₀,Prod.norm_def] using hr
  filter_upwards [hq,hb] with x hq' hb'
  have he₁ := (hh (show dist (x,ψ x) (0,0) < r by exact (dist_zero_right _).trans_lt hb')).1
  have hv (s : ℝ) (hs : s ∈ J) : z (s*x) = run (ψ x) s := by
    have hsb : dist (s*x,restrict (ψ x) s) (0,0) < r :=
      (dist_zero_right _).trans_lt
        ((max_le_max (norm_scale hs x) (norm_restrict (ψ x) s)).trans_lt hb')
    obtain ⟨he₂,hu'⟩ := hh hsb
    have hei : G (s*x,restrict (ψ x) s) = restrict (G (x,ψ x)) s := by
      ext t
      change G (s*x,restrict (ψ x) s) t = G (x,ψ x) (clip (t*s))
      rw [he₁,he₂,clip_val (unit_mul t.property hs)]
      change g (t.val*(s*x),ψ x (clip (t*s))) = g (t.val*s*x,ψ x (clip (t*s)))
      rw [mul_assoc]
    have heq : ψ (s*x) = restrict (ψ x) s := hu' (restrict_eqn hγ hs hq' hei)
    unfold z
    rw [heq]
    change run (ψ x) ((clip 1).val*s) = _
    rw [clip_val ⟨zero_le_one,le_rfl⟩,one_mul]
  refine ⟨G (x,ψ x),?_,?_⟩
  · intro t ht
    rw [hv t ht]
    change G (x,ψ x) (clip t) = _
    rw [he₁,clip_val ht]
    rfl
  · intro t ht
    rw [hv t ht]
    have hd := congrArg (fun w : Arc ↦ w (clip t)) (sub_eq_zero.mp hq')
    change run (ψ x) t = x * ((clip t).val * ∫ u in 0..1, kern γ (G (x,ψ x)) (clip t) u) at hd
    rwa [clip_val ht] at hd

end Dulac.Saddle.Briot
