module

public import Dulac.Dynamics.PatchSection

@[expose] public section

/-!
# Analytic transverse sections at regular points of the closure

Only one side of a section might be physical. The parametrization
extends across the missing side and is locally physical near each
physical point in its image.
-/

namespace Dulac.Surface

open Set Filter Function
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : E → E} {D S : Set E} {x : E}

structure SectionAt (X : E → E) (D S : Set E) (x : E) where
  height : E → ℝ
  arc : ℝ → E
  coord : E → ℝ
  base : arc 0 = x
  height_an : AnalyticAt ℝ height x
  tr : fderiv ℝ height x (X x) ≠ 0
  arc_an : AnalyticAt ℝ arc 0
  coord_an : AnalyticAt ℝ coord x
  maps : ∀ᶠ a in 𝓝 0, arc a ∈ S ∧ coord (arc a) = a ∧ (arc a ∈ D → arc ⁻¹' D ∈ 𝓝 a)
  level : ∀ᶠ y in 𝓝 x, height y = height x → y ∈ S
  covers : ∀ y ∈ S, y ∈ closure D → arc (coord y) = y
  transversal : ∀ y ∈ S, y ∈ closure D → ContainsTransversalAt X (closure D) S y
  single : ∀ K, IsPeriodicOrbit X K → K ⊆ D → (K ∩ S).Subsingleton
  on_level : ∀ y ∈ S, height y = height x

theorem SectionAt.coord_base (h : SectionAt X D S x) : h.coord x = 0 := by
  simpa only [h.base] using h.maps.self_of_nhds.2.1

theorem SectionAt.mem (h : SectionAt X D S x) : x ∈ S :=
  h.level.self_of_nhds rfl

theorem SectionAt.regular (h : SectionAt X D S x) : X x ≠ 0 :=
  fun he => h.tr (by rw [he, map_zero])

namespace Patch

variable [CompleteSpace E] (B : Patch D x)

private theorem section_of_line (hx : x ∈ closure D) (hm : B.Models X)
    (hs : B.SingleCrossing X) (v : Plane) (H K : Plane →L[ℝ] ℝ)
    (hdet : det v (B.model 0) ≠ 0) (hne : H (B.model 0) ≠ 0)
    (hh : H v = 0) (hk : K v = 1) (hlin : ∀ y, H y = 0 → K y • v = y) :
    ∃ S, Nonempty (SectionAt X D S x) := by
  obtain ⟨δ,hδ,hsingle⟩ := hs v hdet
  let g := H ∘ B.coord
  let k := K ∘ B.coord
  let L := fun t : ℝ => t • v
  let σ := B.lift ∘ L
  have hL : AnalyticAt ℝ L 0 := analyticAt_id.smul analyticAt_const
  have hL₀ : L 0 = 0 := zero_smul _ _
  have ht : Tendsto L (𝓝 0) (𝓝 0) := hL₀ ▸ hL.continuousAt.tendsto
  have hσ : AnalyticAt ℝ σ 0 := B.al.comp_of_eq hL hL₀
  have hσ₀ : σ 0 = x := by simp only [σ, comp_apply,hL₀,B.l0]
  have hg : AnalyticAt ℝ g x := (H.analyticAt _).comp B.ac
  have hg₀ : g x = 0 := by simp [g, B.c0]
  have hka : AnalyticAt ℝ k x := (K.analyticAt _).comp B.ac
  have hk₀ : k x = 0 := by simp [k, B.c0]
  have hne' : ∀ᶠ u in 𝓝 0, H (B.model u) ≠ 0 :=
    (H.continuous.continuousAt.comp B.analytic_model.continuousAt).eventually_ne hne
  have hall : ∀ᶠ y in 𝓝 x, AnalyticAt ℝ g y ∧ k y ∈ Ioo (-δ) δ ∧
      (y ∈ closure D → fderiv ℝ g y (X y) ≠ 0 ∧ (g y = 0 → σ (k y) = y)) := by
    filter_upwards [B.ac.eventually_analyticAt, B.lc, B.push hm, B.ct.eventually hne',
      hka.continuousAt (hk₀.symm ▸ Ioo_mem_nhds (neg_neg_of_pos hδ) hδ)]
      with y hy hl hdy hny hky
    refine ⟨(H.analyticAt _).comp hy, hky, fun hy' => ⟨?_, fun hz => ?_⟩⟩
    · rw [show fderiv ℝ g y = H.comp (fderiv ℝ B.coord y) from
        (H.hasFDerivAt.comp y hy.differentiableAt.hasFDerivAt).fderiv,
        ContinuousLinearMap.comp_apply, hdy hy']
      exact hny
    · exact (congrArg B.lift (hlin _ hz)).trans (hl hy')
  obtain ⟨U,hU,ho,hxu⟩ := mem_nhds_iff.mp hall
  let S := {y ∈ U | g y = 0}
  have hcov (y : E) (hy : y ∈ S) (hy' : y ∈ closure D) : σ (k y) = y :=
    ((hU hy.1).2.2 hy').2 hy.2
  refine ⟨S,⟨⟨g, σ, k, hσ₀, hg, (hall.self_of_nhds.2.2 hx).1, hσ, hka, ?_, ?_, hcov, ?_, ?_,
    fun _ hy => hy.2.trans hg₀.symm⟩⟩⟩
  · have hnear : ∀ᶠ t in 𝓝 0, σ t ∈ U := hσ.continuousAt (hσ₀.symm ▸ ho.mem_nhds hxu)
    filter_upwards [ht.eventually B.cl,ht.eventually B.interior,hnear] with t hc hi hu
    have he : B.coord (σ t) = t • v := hc
    refine ⟨⟨hu,?_⟩,?_, fun h => ?_⟩
    · simp [g,he,hh]
    · simp [k,he,hk]
    · exact (show Continuous L from continuous_id.smul continuous_const).continuousAt (hi h)
  · filter_upwards [ho.mem_nhds hxu] with y hy he
    exact ⟨hy,he.trans hg₀⟩
  · intro y hy hm'
    exact ⟨U,g,_,ho,hy.1,fun z hz => (hU hz).1.continuousAt.continuousWithinAt,
      hy.2,(hU hy.1).1.differentiableAt.hasFDerivAt,((hU hy.1).2.2 hm').1,
      fun _ hm'' _ he => ⟨hm'',he⟩⟩
  · rintro s hper hsub y ⟨hy,hy'⟩ z ⟨hz,hz'⟩
    have he := hcov y hy' (subset_closure (hsub hy))
    have he' := hcov z hz' (subset_closure (hsub hz))
    have heq : k y = k z := hsingle _ hper hsub
      ⟨(hU hy'.1).2.1,show σ (k y) ∈ s from he.symm ▸ hy⟩
      ⟨(hU hz'.1).2.1,show σ (k z) ∈ s from he'.symm ▸ hz⟩
    exact he.symm.trans ((congrArg σ heq).trans he')

theorem exists_section (hx : x ∈ closure D) (hm : B.Models X)
    (hs : B.SingleCrossing X) (hr : X x ≠ 0) : ∃ S, Nonempty (SectionAt X D S x) := by
  have hn : B.model 0 ≠ 0 := by
    intro he
    apply hr
    rw [hm.self_of_nhds hx,vector,B.c0,he,map_zero]
  by_cases h : (B.model 0).1 = 0
  · have h' : (B.model 0).2 ≠ 0 := fun he => hn (Prod.ext h he)
    apply B.section_of_line hx hm hs (1,0) (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) (by simpa [det] using h') h' rfl rfl
    intro y hy
    simp [Prod.ext_iff,show y.2 = 0 from hy]
  · apply B.section_of_line hx hm hs (0,1) (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) (by simpa [det] using h) h rfl rfl
    intro y hy
    simp [Prod.ext_iff,show y.1 = 0 from hy]

end Patch
end Dulac.Surface
