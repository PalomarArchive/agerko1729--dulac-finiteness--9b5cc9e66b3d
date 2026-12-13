module

public import Dulac.Saddle.Coordinates

@[expose] public section

/-! # Centring the saddle and choosing an oriented eigenframe -/

noncomputable section

open Set Filter Topology

namespace Dulac.Saddle
open Axis

/-- Signs of the two eigenvectors specify the hyperbolic sector. -/
structure Eigenframe (X : Point → Point) (o : Point) (a b : ℝ) where
  basis : Point ≃L[ℝ] Point
  analytic : AnalyticAt ℝ X o
  zero : X o = 0
  linear : ∀ p, fderiv ℝ X o (basis p) = basis (a*p.1,-b*p.2)
  apos : 0 < a
  bpos : 0 < b

namespace Eigenframe

variable {X : Point → Point} {o : Point} {a b : ℝ} (e : Eigenframe X o a b)

def fromFrame (z : Point) : Point := o + e.basis z

def toFrame (p : Point) : Point := e.basis.symm (p - o)

def field (z : Point) := e.basis.symm (X (e.fromFrame z))

@[simp] lemma from_zero : e.fromFrame 0 = o := by simp [fromFrame]
@[simp] lemma to_origin : e.toFrame o = 0 := by simp [toFrame]
@[simp] lemma from_to (p : Point) : e.fromFrame (e.toFrame p) = p := by simp [fromFrame,toFrame]
@[simp] lemma to_from (p : Point) : e.toFrame (e.fromFrame p) = p := by simp [fromFrame,toFrame]

lemma from_an (z : Point) : AnalyticAt ℝ e.fromFrame z :=
  analyticAt_const.add (e.basis.toContinuousLinearMap.analyticAt z)

lemma to_an (p : Point) : AnalyticAt ℝ e.toFrame p :=
  (e.basis.symm.toContinuousLinearMap.analyticAt _).comp (analyticAt_id.sub analyticAt_const)

lemma from_hd (z : Point) : HasFDerivAt e.fromFrame e.basis.toContinuousLinearMap z :=
  e.basis.hasFDerivAt.const_add o

theorem diagonal : Diagonal e.field a b := by
  have hf := e.analytic.comp_of_eq (e.from_an 0) e.from_zero
  refine ⟨(e.basis.symm.toContinuousLinearMap.analyticAt _).comp hf,
    by simp [field,e.zero],?_,e.apos,e.bpos⟩
  have hX : HasFDerivAt X (fderiv ℝ X o) (e.fromFrame 0) := by
    rw [from_zero]; exact e.analytic.differentiableAt.hasFDerivAt
  have hd := (e.basis.symm.hasFDerivAt.comp 0 (hX.comp 0 (e.from_hd 0))).fderiv
  intro p
  change fderiv ℝ (e.basis.symm ∘ X ∘ e.fromFrame) 0 p = _
  rw [hd]
  change e.basis.symm (fderiv ℝ X o (e.basis p)) = _
  rw [e.linear,e.basis.symm_apply_apply]

theorem coordinates {ρ : ℝ} (hρ : ρ = b/a) {U : Set Point} (hU : U ∈ 𝓝 o) :
    ∃ R > 0, ∀ r : ℝ, 0 < r → r < R → ∃ C : Coordinates X o ρ U,
      HasFDerivAt C.lift (r • e.basis.toContinuousLinearMap) 0 := by
  have hf : Tendsto e.fromFrame (𝓝 0) (𝓝 o) := by
    simpa only [from_zero] using (e.from_an 0).continuousAt.tendsto
  have hg : Tendsto e.toFrame (𝓝 o) (𝓝 0) := by
    simpa only [to_origin] using (e.to_an o).continuousAt.tendsto
  obtain ⟨R,hR,h⟩ := e.diagonal.coordinates hρ (show e.fromFrame ⁻¹' U ∈ 𝓝 0 from hf hU)
  refine ⟨R,hR,?_⟩
  intro r hr hr'
  obtain ⟨C,hd⟩ := h r hr hr'
  let D : Coordinates X o ρ U := {
    lift := e.fromFrame ∘ C.lift, coord := C.coord ∘ e.toFrame
    speed := C.speed, data := C.data
    ratio_pos := C.ratio_pos, small := C.small
    origin := by simp [C.origin]
    left := by filter_upwards [hg.eventually C.left] with p hp; simp [hp]
    right := by intro z hz; simp only [Function.comp_apply,to_from,C.right z hz]
    mem := C.mem
    analytic := by
      intro z hz
      obtain ⟨ha,hb,hc⟩ := C.analytic z hz
      exact ⟨(e.from_an _).comp ha,hb.comp_of_eq (e.to_an _) (e.to_from _),hc⟩
    pos := C.pos
    model := by
      intro z hz
      rw [((e.from_hd _).comp z (C.analytic z hz).1.differentiableAt.hasFDerivAt).fderiv,
        ContinuousLinearMap.comp_apply,C.model z hz]
      exact e.basis.apply_symm_apply _ }
  have he : e.basis.toContinuousLinearMap ∘L (r • ContinuousLinearMap.id ℝ Point) =
      r • e.basis.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro z; simp
  refine ⟨D,?_⟩
  rw [←he]
  exact (e.from_hd _).comp 0 hd

end Eigenframe

end Dulac.Saddle
