module

public import Dulac.Saddle.AxisArcs
public import Dulac.ReturnMap.Endpoint

@[expose] public section

/-! # Order of saddle first exits from uniqueness and transverse motion -/

noncomputable section

open Set Filter Topology

namespace Dulac.Saddle.Coordinates
open Axis

variable {X : Point → Point} {o : Point} {ρ : ℝ} {U : Set Point}
  (C : Coordinates X o ρ U)

private def Segment (X : Point → Point) (U : Set Point) (γ : ℝ → Point) (T : ℝ) :=
  ∀ t ∈ Icc 0 T, γ t ∈ U ∧ HasDerivWithinAt γ (X (γ t)) (Icc 0 T) t

private lemma back {γ : ℝ → Point} {T s : ℝ} (hs : s ∈ Icc 0 T) (h : Segment X U γ T) :
    Segment (-X) U (fun t ↦ γ (s-t)) s := by
  have hm : MapsTo (fun t : ℝ ↦ s-t) (Icc 0 s) (Icc 0 T) := by
    intro t ht
    exact ⟨sub_nonneg.mpr ht.2,(sub_le_self _ ht.1).trans hs.2⟩
  intro t ht
  obtain ⟨ha,hd⟩ := h _ (hm ht)
  refine ⟨ha,?_⟩
  have he := hd.scomp t ((hasDerivAt_id t).const_sub s).hasDerivWithinAt hm
  rw [neg_one_smul ℝ] at he
  exact he

private lemma disjoint_segments {k : NNReal} (hl : LipschitzOnWith k X U)
    {γ η : ℝ → Point} {T S : ℝ} (hγ : Segment X U γ T) (hη : Segment X U η S)
    (h₀ : γ 0 ≠ η 0) {q : Point → ℝ} (he : q (γ 0) = q (η 0))
    (h₁ : StrictAntiOn (q ∘ γ) (Icc 0 T)) (h₂ : StrictAntiOn (q ∘ η) (Icc 0 S))
    {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 S) : γ t ≠ η s := by
  intro h
  have hL : LipschitzOnWith k (-X) U := hl.neg
  have hg := back ht hγ
  have hf := back hs hη
  have hh := segment_unique hL (f := fun u ↦ γ (t-u)) (g := fun u ↦ η (s-u))
    (by simpa using h) hg hf
  have hi : γ (t-min s t) = η (s-min s t) := hh ⟨le_min hs.1 ht.1,le_rfl⟩
  rcases lt_trichotomy s t with hst | hst | hst
  · rw [min_eq_left hst.le,sub_self] at hi
    have ha := h₁ ⟨le_rfl,ht.1.trans ht.2⟩
      ⟨(sub_pos.mpr hst).le,(sub_le_self t hs.1).trans ht.2⟩ (sub_pos.mpr hst)
    simp only [Function.comp_apply,hi,he,lt_self_iff_false] at ha
  · subst t
    simp only [min_self,sub_self] at hi
    exact h₀ hi
  · rw [min_eq_right hst.le,sub_self] at hi
    have ha := h₂ ⟨le_rfl,hs.1.trans hs.2⟩
      ⟨(sub_pos.mpr hst).le,(sub_le_self s ht.1).trans hs.2⟩ (sub_pos.mpr hst)
    simp only [Function.comp_apply,←hi,he,lt_self_iff_false] at ha

private lemma graph_compare {f g : ℝ → Point} {T S : ℝ} (hT : 0 ≤ T) (hS : 0 ≤ S)
    (cf : ContinuousOn f (Icc 0 T)) (cg : ContinuousOn g (Icc 0 S))
    (fx : StrictMonoOn (fun t ↦ (f t).1) (Icc 0 T))
    (fy : StrictAntiOn (fun t ↦ (f t).2) (Icc 0 T))
    (gx : StrictMonoOn (fun t ↦ (g t).1) (Icc 0 S))
    (hd : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 S, f t ≠ g s)
    (hx : (f 0).1 < (g 0).1) (hy : (f 0).2 = (g 0).2) (he : (f T).1 = (g S).1) :
    (f T).2 < (g S).2 := by
  let A := Icc 0 T
  let B := Icc (f 0).1 (f T).1
  have h₀ : 0 ∈ A := ⟨le_rfl,hT⟩
  have h₁ : T ∈ A := ⟨hT,le_rfl⟩
  let F (t : A) : B := ⟨(f t).1,fx.monotoneOn h₀ t.property t.property.1,
    fx.monotoneOn t.property h₁ t.property.2⟩
  have hm : StrictMono F := fun t u h ↦ fx t.property u.property h
  have hs : Function.Surjective F := by
    intro x
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc hT cf.fst x.property
    exact ⟨⟨t,ht⟩,Subtype.ext he⟩
  let e : A ≃o B := hm.orderIsoOfSurjective F hs
  have hg (s : ℝ) (hs : s ∈ Icc 0 S) : (g s).1 ∈ B := by
    exact ⟨hx.le.trans (gx.monotoneOn ⟨le_rfl,hS⟩ hs hs.1),
      (gx.monotoneOn hs ⟨hS,le_rfl⟩ hs.2).trans_eq he.symm⟩
  let v (s : Icc 0 S) : B := ⟨(g s).1,hg s s.property⟩
  have hv : Continuous v := cg.domRestrict.fst.subtype_mk _
  let u (s : ℝ) := e.symm (v (projIcc 0 S hS s))
  have hu : Continuous u := e.symm.continuous.comp (hv.comp continuous_projIcc)
  have hx' (s : ℝ) (hs : s ∈ Icc 0 S) : (f (u s)).1 = (g s).1 := by
    have hi := congrArg Subtype.val (e.apply_symm_apply (v (projIcc 0 S hS s)))
    change (f (u s)).1 = (g (projIcc 0 S hS s)).1 at hi
    simpa only [projIcc_of_mem _ hs] using hi
  have hu₀ : 0 < (u 0).val := lt_of_le_of_ne (u 0).property.1 (fun h ↦ by
    have h' := hx' 0 ⟨le_rfl,hS⟩
    rw [←h] at h'
    exact hx.ne h')
  have hu₁ : (u S).val = T := fx.injOn (u S).property h₁ ((hx' S ⟨hS,le_rfl⟩).trans he.symm)
  let Δ (s : ℝ) := (f (u s)).2 - (g s).2
  have hc : ContinuousOn Δ (Icc 0 S) :=
    (cf.domRestrict.snd.comp hu).continuousOn.sub cg.snd
  have hΔ : Δ 0 < 0 := sub_neg.mpr ((fy h₀ (u 0).property hu₀).trans_eq hy)
  by_contra! hn
  have hΔ' : 0 ≤ Δ S := by unfold Δ; rw [hu₁]; exact sub_nonneg.mpr hn
  obtain ⟨s,hs,hz⟩ := intermediate_value_Icc hS hc ⟨hΔ.le,hΔ'⟩
  exact hd _ (u s).property _ hs (Prod.ext (hx' s hs) (sub_eq_zero.mp hz))

lemma sector_motion {T : ℝ} {γ : ℝ → Point}
    (hf : ∀ t ∈ Icc 0 T, γ t ∈ U ∧ HasDerivWithinAt γ (X (γ t)) (Icc 0 T) t ∧
      0 < (C.coord (γ t)).1 ∧ (C.coord (γ t)).1 ≤ 1 ∧
      0 < (C.coord (γ t)).2 ∧ (C.coord (γ t)).2 ≤ 1+C.data.δ)
    (he : ∀ t ∈ Icc 0 T, C.lift (C.coord (γ t)) = γ t) :
    ContinuousOn (C.coord ∘ γ) (Icc 0 T) ∧
      StrictMonoOn (fun t ↦ (C.coord (γ t)).1) (Icc 0 T) ∧
      StrictAntiOn (fun t ↦ (C.coord (γ t)).2) (Icc 0 T) := by
  let D (t : ℝ) := fderiv ℝ C.coord (γ t) (X (γ t))
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (C.coord ∘ γ) (D t) (Icc 0 T) t ∧ 0 < (D t).1 ∧ (D t).2 < 0 := by
    obtain ⟨_,hγ,hx,hx',hy,hy'⟩ := hf t ht
    have hz : ‖C.coord (γ t)‖ < 2 := by
      rw [Prod.norm_def,Real.norm_of_nonneg hx.le,Real.norm_of_nonneg hy.le,max_lt_iff]
      constructor <;> linarith [C.data.small]
    have h₁ := C.horizontal_sign hz hx
    have h₂ := C.vertical_sign hz hy
    have ha := (C.analytic _ hz.le).2.1
    rw [he t ht] at h₁ h₂ ha
    exact ⟨ha.differentiableAt.hasFDerivAt.comp_hasDerivWithinAt t hγ,h₁,h₂⟩
  have hc : ContinuousOn (C.coord ∘ γ) (Icc 0 T) := fun t ht ↦ (hd t ht).1.continuousWithinAt
  refine ⟨hc,strictMonoOn_of_deriv_pos (convex_Icc 0 T) hc.fst ?_,
    strictAntiOn_of_deriv_neg (convex_Icc 0 T) hc.snd ?_⟩
  · intro t ht
    obtain ⟨hd',h₁,_⟩ := hd t (interior_subset ht)
    have hh : HasDerivAt (fun t ↦ (C.coord (γ t)).1) (D t).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
        (hd'.hasDerivAt (mem_interior_iff_mem_nhds.mp ht))
    exact hh.deriv.symm ▸ h₁
  · intro t ht
    obtain ⟨hd',_,h₂⟩ := hd t (interior_subset ht)
    have hh : HasDerivAt (fun t ↦ (C.coord (γ t)).2) (D t).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
        (hd'.hasDerivAt (mem_interior_iff_mem_nhds.mp ht))
    exact hh.deriv.symm ▸ h₂

theorem order {k : NNReal} (hl : LipschitzOnWith k X U) {s u y z : ℝ}
    (hp : C.Passes s y) (hq : C.Passes u z) (hs : s < u) : y < z := by
  obtain ⟨T,hT,f,_,_,hf,_,h₀,h₁,he⟩ := hp
  obtain ⟨S,hS,g,_,_,hg,_,h₀',h₁',he'⟩ := hq
  obtain ⟨cf,fx,fy⟩ := C.sector_motion hf he
  obtain ⟨cg,gx,gy⟩ := C.sector_motion hg he'
  have hh : f 0 ≠ g 0 := by
    intro h
    rw [h,h₀'] at h₀
    exact hs.ne (congrArg Prod.fst h₀.symm)
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) (hs : s ∈ Icc 0 S) :
      C.coord (f t) ≠ C.coord (g s) := by
    have hi : f t ≠ g s := disjoint_segments hl
      (fun t ht ↦ ⟨(hf t ht).1,(hf t ht).2.1⟩) (fun t ht ↦ ⟨(hg t ht).1,(hg t ht).2.1⟩)
      hh (q := fun p ↦ (C.coord p).2) (by rw [h₀,h₀']) fy gy ht hs
    intro h
    exact hi ((he t ht).symm.trans ((congrArg C.lift h).trans (he' s hs)))
  have hi := graph_compare hT.le hS.le cf cg fx fy gx hd
    (by simpa only [Function.comp_apply,h₀,h₀'] using hs)
    (by simp only [Function.comp_apply,h₀,h₀'])
    (by simp only [Function.comp_apply,h₁,h₁'])
  simpa only [Function.comp_apply,h₁,h₁'] using hi

theorem positive {s y : ℝ} (h : C.Passes s y) : 0 < y := by
  obtain ⟨T,hT,f,_,_,hf,_,_,he,_⟩ := h
  have hi := (hf T ⟨hT.le,le_rfl⟩).2.2.2.2.1
  rwa [he] at hi

theorem increasing {k : NNReal} (hl : LipschitzOnWith k X U) {f : ℝ → ℝ}
    (h : ∀ᶠ s in ReturnMap.right, C.Passes s (f s)) (ht : Tendsto f ReturnMap.right (𝓝 0)) :
    ReturnMap.IncreasingGerm f :=
  ⟨tendsto_nhdsWithin_iff.mpr ⟨ht,h.mono (fun _ h ↦ C.positive h)⟩,
    {s | C.Passes s (f s)},h,fun _ hx _ hy hxy ↦ C.order hl hx hy hxy⟩

end Dulac.Saddle.Coordinates
