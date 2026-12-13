module

public import Dulac.Surface.Boundary

@[expose] public section

/-! # Interchanging the two axes of a local resolution -/

namespace Dulac.Surface.Patch

open Filter Function Set Resolution
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Set E} {p : E} (B : Patch D p)

noncomputable section

def J : Plane →L[ℝ] Plane := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

@[simp] theorem JJ (u : Plane) : J (J u) = u := rfl

theorem J_lim : Tendsto J (𝓝 0) (𝓝 0) := by simpa using J.continuous.tendsto 0

theorem eval_flip (p : Poly) (u : Plane) : eval (flip p) u = eval p (J u) := by
  have he := v2_flip p u.1 u.2
  rw [Geometry.v2_real,Geometry.v2_real] at he
  exact Complex.ofReal_injective he

def swap : Patch D p where
  coord := J ∘ B.coord
  lift := B.lift ∘ J
  ac := (J.analyticAt _).comp B.ac
  al := B.al.comp_of_eq (J.analyticAt _) (map_zero J)
  c0 := by simp [B.c0]
  l0 := by simp [B.l0]
  cl := by filter_upwards [J_lim.eventually B.cl] with _ hu; simp [hu]
  lc := by filter_upwards [B.lc] with _ hx hm; simp [hx hm]
  interior := (J_lim.eventually B.interior).mono fun u hu hx =>
    (J.continuous.tendsto u).eventually (hu hx)
  P := flip B.Q
  Q := flip B.P
  rate := B.rate ∘ J
  ar := B.ar.comp_of_eq (J.analyticAt _) (map_zero J)
  nz := by simpa using B.nz

theorem boundary_swap (hb : B.Boundary) : B.swap.Boundary := by
  constructor
  · intro f hf h0
    exact hb.arc (J ∘ f) ((J.analyticAt _).comp hf) (by simp [h0])
  · intro hx v
    obtain ⟨c,hc⟩ := hb.side hx (J v)
    exact ⟨c, by simpa only [swap,comp_apply,map_smul] using hc⟩

theorem model_swap (u : Plane) : B.swap.model u = J (B.model (J u)) := by
  simp only [model, swap, field, comp_apply, eval_flip, map_smul]
  rfl

theorem models_swap [CompleteSpace E] {X : E → E} (h : B.Models X) : B.swap.Models X := by
  filter_upwards [h, B.ct.eventually B.al.eventually_analyticAt] with y hy ha hm
  have hd : DifferentiableAt ℝ B.lift (J (J (B.coord y))) := by rw [JJ]; exact ha.differentiableAt
  rw [hy hm, vector, vector, model_swap]
  change _ = fderiv ℝ (B.lift ∘ J) (J (B.coord y)) (J (B.model (J (J (B.coord y)))))
  rw [fderiv_comp _ hd J.differentiableAt, J.fderiv, ContinuousLinearMap.comp_apply, JJ, JJ]

theorem dir_swap (G : Frame B) (F : Frame B.swap) (v : E) :
    F.dir (p,v) = J (G.dir (p,v)) := by
  simp only [Frame.dir, F.c0, G.c0]
  change fderiv ℝ (J ∘ B.coord) p v = _
  rw [fderiv_comp _ J.differentiableAt B.ac.differentiableAt, J.fderiv, ContinuousLinearMap.comp_apply]

end
end Dulac.Surface.Patch
