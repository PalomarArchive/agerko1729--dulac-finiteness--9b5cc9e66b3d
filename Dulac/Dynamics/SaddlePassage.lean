module

public import Dulac.Dynamics.SaddleWindow
public import Dulac.Saddle.Noncrossing

@[expose] public section

/-!
# Identifying passages between adapted sections

A confined trajectory joining two section points off the axes
has a growing first coordinate and a decreasing second coordinate.
They are positive throughout. Hence the confined trajectory is
already a first exit in the sense of the saddle theorem.
-/

namespace Dulac.Saddle.Coordinates

open Set Filter Function Surface
open scoped Topology

private theorem growing_positive {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hn : f 0 ≠ 0)
    (hp : 0 < f T) (hd : ∀ t ∈ Icc 0 T, ∃ c > (0:ℝ), HasDerivAt f (c * f t) t) :
    (∀ t ∈ Icc 0 T, 0 < f t) ∧ StrictMonoOn f (Icc 0 T) := by
  have hc : ContinuousOn f (Icc 0 T) := by
    intro t ht
    obtain ⟨_,_,h⟩ := hd t ht
    exact h.continuousAt.continuousWithinAt
  let g := fun t => f t * f t
  have hg : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ g t ∧ 0 ≤ deriv g t := by
    intro t ht
    obtain ⟨c,hc,h⟩ := hd t ht
    have h' : HasDerivAt g (2*c*(f t)^2) t := (h.mul h).congr_deriv (by ring)
    exact ⟨h'.differentiableAt,h'.deriv.symm ▸ by positivity⟩
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 T) (show ContinuousOn g _ from hc.mul hc)
    (fun t ht => (hg t (interior_subset ht)).1.differentiableWithinAt)
    (fun t ht => (hg t (interior_subset ht)).2)
  have hne (t : ℝ) (ht : t ∈ Icc 0 T) : f t ≠ 0 := by
    have he := hmono (left_mem_Icc.mpr hT.le) ht ht.1
    exact mul_self_pos.mp ((mul_self_pos.mpr hn).trans_le he)
  have hpos (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < f t := by
    by_contra! h
    obtain ⟨u,hu,he⟩ := isPreconnected_Icc.intermediate_value ht (right_mem_Icc.mpr hT.le) hc ⟨h,hp.le⟩
    exact hne u hu he
  refine ⟨hpos,strictMonoOn_of_deriv_pos (convex_Icc 0 T) hc ?_⟩
  intro t ht
  obtain ⟨c,hc,h⟩ := hd t (interior_subset ht)
  rw [h.deriv]
  exact mul_pos hc (hpos t (interior_subset ht))

variable {X : Plane → Plane} {o : Plane} {ρ : ℝ} {U : Set Plane} (C : Coordinates X o ρ U)

theorem passes_of_runs {s y : ℝ} (hs : |s| < 1) (hy : |y| < 1) (hs' : s ≠ 0) (hy' : y ≠ 0)
    (h : Runs X C.zone (C.entry s) (C.exit y)) : C.Passes s y := by
  obtain ⟨T,γ,hT,h₀,hT',hd⟩ := h
  let z := C.coord ∘ γ
  have he₀ : z 0 = (s,1) := by
    simp only [z,comp_apply,h₀,entry]
    apply C.right
    simpa [Prod.norm_def,Real.norm_eq_abs] using hs.le.trans (by norm_num : (1:ℝ) ≤ 2)
  have he₁ : z T = (1,y) := by
    simp only [z,comp_apply,hT',exit]
    apply C.right
    simpa [Prod.norm_def,Real.norm_eq_abs] using hy.le.trans (by norm_num : (1:ℝ) ≤ 2)
  let a := fun t => C.speed (z t)
  let b := fun t => a t * ρ * (1 + C.data.perturb (z t).1 (z t).2)
  have hdiff (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt z (a t * (z t).1,-b t * (z t).2) t ∧ 0 < a t ∧ 0 < b t := by
    obtain ⟨hγ,hmem⟩ := hd t ht
    have hnorm : ‖z t‖ < 2 := hmem.1
    have he := (C.analytic_coord hmem).differentiableAt.hasFDerivAt.comp_hasDerivAt t hγ
    have he' := C.push hnorm
    rw [show C.lift (z t) = γ t from hmem.2] at he'
    have hp := C.pos _ hnorm.le
    refine ⟨he.congr_deriv ?_,hp,mul_pos (mul_pos hp C.ratio_pos) (C.factor_pos hnorm.le)⟩
    rw [he']
    apply Prod.ext
    · rfl
    · simp [Prepared.model,a,b]
      ring
  let f := fun t => (z t).1
  let g := fun t => (z (T-t)).2
  have hf : f 0 = s := congrArg Prod.fst he₀
  have hf' : f T = 1 := congrArg Prod.fst he₁
  have hg : g 0 = y := by simp [g,he₁]
  have hg' : g T = 1 := by simp [g,he₀]
  have ht' (t) (ht : t ∈ Icc 0 T) : T-t ∈ Icc 0 T := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have hfd (t : ℝ) (ht : t ∈ Icc 0 T) : ∃ c > (0:ℝ), HasDerivAt f (c * f t) t := by
    obtain ⟨h,ha,_⟩ := hdiff t ht
    exact ⟨_,ha,(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h⟩
  have hgd (t : ℝ) (ht : t ∈ Icc 0 T) : ∃ c > (0:ℝ), HasDerivAt g (c * g t) t := by
    obtain ⟨h,_,hb⟩ := hdiff _ (ht' t ht)
    have h' := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (T-t) h
    refine ⟨_,hb,?_⟩
    simpa [g,comp_def] using h'.comp t ((hasDerivAt_id' t).const_sub T)
  obtain ⟨hx,hxm⟩ := growing_positive hT (hf.symm ▸ hs') (by rw [hf']; exact zero_lt_one) hfd
  obtain ⟨hy,hym⟩ := growing_positive hT (hg.symm ▸ hy') (by rw [hg']; exact zero_lt_one) hgd
  have hmT := right_mem_Icc.mpr hT.le
  refine ⟨T,hT,γ,h₀,hT',?_,?_,he₀,he₁,fun t ht => (hd t ht).2.2⟩
  · intro t ht
    have hyt : g (T-t) = (C.coord (γ t)).2 := by simp [g,z]
    have hy' := hym.monotoneOn (ht' _ ht) hmT (ht' _ ht).2
    rw [hyt,hg'] at hy'
    exact ⟨C.zone_sub (hd t ht).2,(hd t ht).1.hasDerivWithinAt,hx t ht,
      (hxm.monotoneOn ht hmT ht.2).trans_eq hf',hyt ▸ hy _ (ht' t ht),
      hy'.trans (le_add_of_nonneg_right C.data.pos.le)⟩
  · intro t ht
    exact (hxm (Ico_subset_Icc_self ht) hmT ht.2).trans_eq hf'

end Dulac.Saddle.Coordinates
