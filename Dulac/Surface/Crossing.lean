module

public import Dulac.Surface.Boundary
public import Dulac.Dynamics.PatchSection
public import Dulac.Dynamics.PlanarCrossing

@[expose] public section

/-! # Transversality along a physical section -/

namespace Dulac.Surface

open Set Filter Function
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def Independent (x v : E) : Prop := ∀ c d : ℝ, c • x = d • v → c = 0 ∧ d = 0

theorem independent_det (x v : Plane) : Independent x v ↔ det x v ≠ 0 := by
  constructor
  · intro h he
    have h₁ : v.1 • x = x.1 • v := by
      apply Prod.ext
      · exact mul_comm _ _
      · change v.1 * x.2 = x.1 * v.2
        unfold det at he
        linarith
    have h₂ : v.2 • x = x.2 • v := by
      apply Prod.ext
      · change v.2 * x.1 = x.2 * v.1
        unfold det at he
        linarith
      · exact mul_comm _ _
    have hx : x = 0 := Prod.ext (h _ _ h₁).2 (h _ _ h₂).2
    exact one_ne_zero (h 1 0 (by simp [hx])).1
  · intro h c d he
    have h₁ : c * x.1 = d * v.1 := congrArg Prod.fst he
    have h₂ : c * x.2 = d * v.2 := congrArg Prod.snd he
    have hc : c * det x v = 0 := by unfold det; linear_combination v.2 * h₁ - v.1 * h₂
    have hd : d * det x v = 0 := by unfold det; linear_combination x.2 * h₁ - x.1 * h₂
    exact ⟨(mul_eq_zero.mp hc).resolve_right h, (mul_eq_zero.mp hd).resolve_right h⟩

theorem Independent.symm {x v : E} (h : Independent x v) : Independent v x :=
  fun c d he => (h d c he.symm).symm

theorem Independent.map {x v : E} (L : E →L[ℝ] F) (h : Independent x v)
    (hi : Injective L) : Independent (L x) (L v) :=
  fun c d he => h c d (hi (by simpa only [map_smul] using he))

theorem Independent.of_map {x v : E} {a : ℝ} (L : E →L[ℝ] F)
    (h : Independent (L (a • x)) (L v)) (ha : a ≠ 0) : Independent x v := by
  intro c d he
  have hh : (c/a) • L (a • x) = d • L v := by
    rw [← map_smul, ← map_smul, smul_smul, div_mul_cancel₀ _ ha, he]
  obtain ⟨hc,hd⟩ := h _ _ hh
  exact ⟨(div_eq_zero_iff.mp hc).resolve_right ha,hd⟩

/-- The one-crossing property on the open physical part. -/
def Crossing (X : E → E) (D : Set E) : Prop :=
  ∀ K, IsPeriodicOrbit X K → K ⊆ D → ∀ (f : ℝ → E) (I : Set ℝ), IsOpen I → I.OrdConnected →
    (∀ t ∈ I, AnalyticAt ℝ f t ∧ f t ∈ D ∧ Independent (X (f t)) (deriv f t)) →
    (I ∩ f ⁻¹' K).Subsingleton

theorem plane_crossing {X : Plane → Plane} (hX : ContDiff ℝ 1 X) : Crossing X univ := by
  intro K hK _ f I _ hI hf
  exact hK.one_crossing hX hI (fun t ht => (hf t ht).1.differentiableAt.hasDerivAt)
    (fun t ht => (hf t ht).1.deriv.continuousAt.continuousWithinAt)
    (fun t ht => (independent_det _ _).mp (hf t ht).2.2)

variable [CompleteSpace E] {X : E → E} {D : Set E} {x : E} (B : Patch D x)

theorem Patch.singleCrossing (h : B.Models X) (hb : B.Boundary) (hc : Crossing X D) :
    B.SingleCrossing X := by
  intro v hv
  let f := fun t : ℝ => B.lift (t • v)
  have hdet : ContinuousAt (fun u => det v (B.model u)) 0 :=
    (continuousAt_const.mul B.analytic_model.continuousAt.snd).sub
      (continuousAt_const.mul B.analytic_model.continuousAt.fst)
  have he : ∀ᶠ t in 𝓝 0, f t ∈ D → f ⁻¹' D ∈ 𝓝 t ∧
      AnalyticAt ℝ f t ∧ Independent (X (f t)) (deriv f t) := by
    filter_upwards [(line_lim v).eventually (hdet.eventually_ne hv),
      (line_lim v).eventually (B.al.eventually_analyticAt.and (B.cl.and (B.interior.and B.inverse_derivative))),
      (B.lt.comp (line_lim v)).eventually h] with t ht hh hm hy
    obtain ⟨ha,hl,ho,hi⟩ := hh
    have hd : HasDerivAt (fun s : ℝ => s • v) v t := by
      simpa using (hasDerivAt_id t).smul_const v
    refine ⟨hd.continuousAt (ho hy), ha.comp_of_eq (line_an _ _) rfl, ?_⟩
    have he' : X (f t) = fderiv ℝ B.lift (t • v) (B.model (t • v)) := by
      simpa [f, vector, hl] using hm (subset_closure hy)
    have hd' : deriv f t = fderiv ℝ B.lift (t • v) v :=
      (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => s • v) t hd).deriv
    rw [he',hd']
    exact ((independent_det _ _).mpr ht).symm.map _ (LeftInverse.injective hi)
  obtain ⟨a,ha,h₁⟩ := small_interval he
  obtain ⟨b,hb,h₂⟩ := hb.segment v
  let δ := min a b
  have hδ₁ : Ioo (-δ) δ ⊆ Ioo (-a) a := Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hδ₂ : Ioo (-δ) δ ⊆ Ioo (-b) b := Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  let I := Ioo (-δ) δ ∩ f ⁻¹' D
  have ho : IsOpen I := isOpen_iff_mem_nhds.mpr fun t ht =>
    inter_mem (isOpen_Ioo.mem_nhds ht.1) (h₁ t (hδ₁ ht.1) ht.2).1
  have hI : I.OrdConnected := ⟨fun _ h₃ _ h₄ _ ht => ⟨ordConnected_Ioo.out h₃.1 h₄.1 ht,
    (h₂.out ⟨hδ₂ h₃.1,h₃.2⟩ ⟨hδ₂ h₄.1,h₄.2⟩ ht).2⟩⟩
  refine ⟨δ,lt_min ha hb,fun K hK hD => ?_⟩
  have hh := hc K hK hD f I ho hI fun t ht =>
    ⟨(h₁ _ (hδ₁ ht.1) ht.2).2.1,ht.2,(h₁ _ (hδ₁ ht.1) ht.2).2.2⟩
  exact fun _ ht _ hs => hh ⟨⟨ht.1,hD ht.2⟩,ht.2⟩ ⟨⟨hs.1,hD hs.2⟩,hs.2⟩

end Dulac.Surface
