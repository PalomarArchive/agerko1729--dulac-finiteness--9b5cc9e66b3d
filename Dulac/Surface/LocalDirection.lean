module

public import Dulac.Surface.Direction
public import Dulac.Surface.Glue
public import Dulac.Surface.Difference

@[expose] public section

/-! # The two planar coordinates of an ambient direction -/

namespace Dulac.Surface

open Filter Set Function
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {D : Set E} {p : E}

noncomputable section

structure Frame (B : Patch D p) where
  c : E → (E →L[ℝ] Plane)
  l : Plane → (Plane →L[ℝ] E)
  ac : AnalyticAt ℝ c p
  al : AnalyticAt ℝ l 0
  c0 : c p = fderiv ℝ B.coord p
  l0 : l 0 = fderiv ℝ B.lift 0
  dc : ∀ᶠ x in 𝓝 p, B.coord x = c x (x-p)
  dl : ∀ᶠ u in 𝓝 (0 : Plane), B.lift u - p = l u u

theorem Patch.frame (B : Patch D p) : Nonempty (Frame B) := by
  obtain ⟨c,hc,hc0,dc⟩ := analytic_difference B.ac
  obtain ⟨l,hl,hl0,dl⟩ := analytic_difference B.al
  simp only [B.c0, sub_zero] at dc
  simp only [B.l0, sub_zero] at dl
  exact ⟨⟨c,l,hc,hl,hc0,hl0,dc,dl⟩⟩

theorem analytic_apply {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {L : U → (V →L[ℝ] W)} {f : U → V} {u : U}
    (hL : AnalyticAt ℝ L u) (hf : AnalyticAt ℝ f u) :
    AnalyticAt ℝ (fun y => L y (f y)) u :=
  ((ContinuousLinearMap.id ℝ (V →L[ℝ] W)).analyticAt_bilinear _).comp (hL.prod hf)

namespace Frame

variable {B : Patch D p} (G : Frame B) (S : Energy E)

theorem inverse (v : Plane) : G.c p (G.l 0 v) = v := by
  rw [G.c0, G.l0]
  simpa [B.l0] using B.inverse_derivative.self_of_nhds v

theorem injective : Injective (G.l 0) := LeftInverse.injective G.inverse

def dir (y : E × E) : Plane := G.c y.1 y.2

omit [CompleteSpace E] in
theorem dir_an (v : E) : AnalyticAt ℝ G.dir (p,v) :=
  analytic_apply (G.ac.comp_of_eq analyticAt_fst rfl) analyticAt_snd

omit [CompleteSpace E] in
theorem plane_ray (v : E) :
    ∀ᶠ y in 𝓝 (p,v), y ∈ closure (S.lifted D p) →
      B.coord y.1 = S.len (y.1 - p) • G.dir y := by
  filter_upwards [(continuous_fst.tendsto (p,v)).eventually G.dc] with y hy hm
  rw [hy]
  conv_lhs => arg 2; rw [S.ray hm]
  exact map_smul _ _ _

/-- This identity holds even on the exceptional fibre. It is first
proved off the fibre by cancellation, then extended by continuity. -/
theorem ambient_ray (v : E) :
    ∀ᶠ y in 𝓝 (p,v), y ∈ closure (S.lifted D p) →
      G.l (B.coord y.1) (G.dir y) = y.2 := by
  have ha : AnalyticAt ℝ (fun y : E × E => G.l (B.coord y.1) (G.dir y)) (p,v) :=
    analytic_apply ((G.al.comp_of_eq B.ac B.c0).comp_of_eq analyticAt_fst rfl) (G.dir_an v)
  apply near_closure (ha.eventually_analyticAt.mono fun _ he => he.continuousAt)
    (.of_forall fun _ => continuous_snd.continuousAt)
  filter_upwards [G.plane_ray S v, (continuous_fst.tendsto (p,v)).eventually
    (B.lc.and (B.ct.eventually G.dl))] with y hy he hm
  have hn : y.1 ≠ p := by obtain ⟨x,hx,rfl⟩ := hm; exact hx.2
  have hx := subset_closure hm
  have hh := he.2
  rw [he.1 (S.proj_mem hx), S.ray hx] at hh
  nth_rw 2 [hy hx] at hh
  rw [map_smul] at hh
  exact smul_right_injective E (S.len_pos (sub_ne_zero.mpr hn)).ne' hh.symm

theorem exceptional {v : E} (hv : (p,v) ∈ closure (S.lifted D p)) :
    G.l 0 (G.dir (p,v)) = v ∧ G.dir (p,v) ≠ 0 := by
  have he := (G.ambient_ray S v).self_of_nhds hv
  simp only [B.c0] at he
  refine ⟨he, fun h => ?_⟩
  have hz : v = 0 := by rw [← he, h, map_zero]
  simpa [hz] using S.val_one hv

end Frame
end
end Dulac.Surface
