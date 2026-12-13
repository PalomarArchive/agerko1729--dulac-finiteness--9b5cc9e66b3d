module

public import Dulac.Dynamics.VertexChart
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Triangular elementary points

Linear changes in the chart conjugate the differential. When
the two eigenvalues have nonpositive product and at least one
is nonzero this gives diagonal saddle or saddle-node coordinates.
-/

namespace Dulac.Vertex.Chart

open Set Filter Function
open scoped Topology

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : E → E} {C : Set E} {p : E}

def Triangular (B : Chart X C p) : Prop :=
  ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
    ∀ v, fderiv ℝ B.field (B.coord p) v = (a*v.1, c*v.1 + b*v.2)

def SaddleDiagonal (B : Chart X C p) : Prop :=
  ∃ a b : ℝ, a ≠ 0 ∧ a*b ≤ 0 ∧
    ∀ v, fderiv ℝ B.field (B.coord p) v = (a*v.1, b*v.2)

theorem SaddleDiagonal.diagonal {B : Chart X C p} (h : B.SaddleDiagonal) : B.Diagonal := by
  obtain ⟨a, b, hn, hs, hD⟩ := h
  refine ⟨a, b, ?_, hD⟩
  rcases hn.lt_or_gt with ha | ha
  · exact Or.inr ⟨ha, ha.trans_le (nonneg_of_mul_nonpos_right hs ha)⟩
  · exact Or.inl ⟨ha, lt_of_le_of_lt (nonpos_of_mul_nonpos_right hs ha) ha⟩

variable (B : Chart X C p) (L : Plane ≃L[ℝ] Plane)

/-- Change only the planar coordinates in the chart. -/
def rechart : Chart X C p where
  mem := B.mem
  domain := B.domain
  nhds := B.nhds
  closed := B.closed
  coord := L ∘ B.coord
  field := L ∘ B.field ∘ L.symm
  smooth := by
    have h : ContDiffAt ℝ 1 B.field (L.symm (L (B.coord p))) := by simpa using B.smooth
    exact L.contDiff.contDiffAt.comp _ (h.comp _ L.symm.contDiff.contDiffAt)
  inj := fun _ hy _ hz he => B.inj hy hz (L.injective he)
  push := by
    intro y hy
    obtain ⟨D, hd, he⟩ := B.push y hy
    exact ⟨L.toContinuousLinearMap.comp D, L.hasFDerivAt.comp y hd, by simp [he]⟩

theorem rechart_differential (v : Plane) :
    fderiv ℝ (B.rechart L).field ((B.rechart L).coord p) v =
      L (fderiv ℝ B.field (B.coord p) (L.symm v)) := by
  have h : HasFDerivAt B.field (fderiv ℝ B.field (B.coord p)) (L.symm (L (B.coord p))) := by
    rw [L.symm_apply_apply]
    exact (B.smooth.differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ (L ∘ B.field ∘ L.symm) (L (B.coord p)) v = _
  rw [(L.hasFDerivAt.comp _ (h.comp _ L.symm.hasFDerivAt)).fderiv]
  rfl

/-- Lower triangular linear coordinate change. -/
def shear (u s : ℝ) (hs : s ≠ 0) : Plane ≃L[ℝ] Plane :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (v.1, u*v.1 + s*v.2)
      invFun := fun v => (v.1, (v.2 - u*v.1)/s)
      map_add' := by intro v w; simp [Prod.ext_iff]; ring
      map_smul' := by intro r v; simp [Prod.ext_iff]; ring
      left_inv := by intro v; simp [hs]
      right_inv := by intro v; simp [Prod.ext_iff]; field_simp; ring }

theorem shear_differential {a b c : ℝ}
    (hD : ∀ v, fderiv ℝ B.field (B.coord p) v = (a*v.1, c*v.1 + b*v.2))
    (u s : ℝ) (hs : s ≠ 0) (v : Plane) :
    let D := B.rechart (shear u s hs)
    fderiv ℝ D.field (D.coord p) v = (a*v.1, ((a-b)*u + s*c)*v.1 + b*v.2) := by
  dsimp only
  rw [B.rechart_differential, hD]
  change (a*v.1, u*(a*v.1) + s*(c*v.1 + b*((v.2-u*v.1)/s))) = _
  congr 1
  field_simp
  ring

theorem saddle_of_triangular {a b c : ℝ}
    (hD : ∀ v, fderiv ℝ B.field (B.coord p) v = (a*v.1, c*v.1 + b*v.2))
    (hn : a ≠ 0 ∨ b ≠ 0) (hs : a*b ≤ 0) :
    ∃ L : Plane ≃L[ℝ] Plane, (B.rechart L).SaddleDiagonal := by
  have hab : a - b ≠ 0 := by
    intro he
    have he' := sub_eq_zero.mp he
    subst b
    exact hs.not_gt (mul_self_pos.mpr (hn.elim id id))
  let u := -c / (a-b)
  let L := shear u 1 one_ne_zero
  have helim : (a-b)*u + 1*c = 0 := by dsimp [u]; field_simp; ring
  have hd (v : Plane) : L (fderiv ℝ B.field (B.coord p) (L.symm v)) = (a*v.1, b*v.2) := by
    rw [← B.rechart_differential]
    simpa only [helim, zero_mul, zero_add] using B.shear_differential hD u 1 one_ne_zero v
  rcases hn with ha | hb
  · exact ⟨L, a, b, ha, hs, fun v => (B.rechart_differential L v).trans (hd v)⟩
  let M := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  refine ⟨L.trans M, b, a, hb, by rwa [mul_comm], ?_⟩
  intro v
  rw [B.rechart_differential]
  change M (L (fderiv ℝ B.field (B.coord p) (L.symm (M.symm v)))) = _
  rw [hd]
  rfl

end
end Dulac.Vertex.Chart
