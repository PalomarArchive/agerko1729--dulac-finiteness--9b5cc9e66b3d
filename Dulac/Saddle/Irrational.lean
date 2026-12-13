module

public import Dulac.Saddle.Eigenframe
public import Dulac.Saddle.FirstExit
public import Dulac.Saddle.Chamber

@[expose] public section

/-! # The irrational saddle passage in physical coordinates -/

noncomputable section

open Set Filter Topology Dulac.Recovery

namespace Dulac.Saddle

variable {X : Axis.Point → Axis.Point} {o : Axis.Point} {a b : ℝ}
  {ρ : Ratio} {U : Set Axis.Point}

private lemma logarithmic {s L : ℝ} (hs : s ∈ Ioo 0 (Real.exp (-L))) :
    L < -Real.log s := by
  have h := (Real.log_lt_iff_lt_exp hs.1).mpr hs.2
  linarith

private lemma as_power {s : ℝ} (hs : 0 < s) (t : ℝ) :
    Real.exp (-t * -Real.log s) = s^t := by
  rw [Real.rpow_def_of_pos hs]
  congr 1
  ring

/-- Formula (5.2) for the unique first exit in the original field. -/
theorem Coordinates.power_passage (C : Coordinates X o ρ.val U)
    (hi : Irrational ρ.val) {k : NNReal} (hl : LipschitzOnWith k X U) :
    ∃ (d : Core) (Q : Ser ρ.grid d ℂ) (h : Algebra.InChamber (Ser.radial Q)),
      d.κ = 1/ρ.lower ∧ h.expansion 0 = 0 ∧ ‖Q‖ ≤ C.data.δ ∧
      ∀ s ∈ Ioo 0 (Real.exp (-d.L)), let q := Ser.radial Q (fun _ ↦ s)
        q.im = 0 ∧ ∀ y, C.Passes s y ↔ y = s^ρ.val * (1+q.re) := by
  obtain ⟨d,Q,hκ,hz,hb,he⟩ := C.passage hi
  have hg := Ser.inChamber Q ρ.grid_fg
  refine ⟨d,Q,hg,hκ,(Ser.radial_expansion Q hg 0).trans hz,hb,?_⟩
  intro s hs
  have hx := logarithmic hs
  have hv := he (-Real.log s) hx
  rw [neg_neg,Real.exp_log hs.1,as_power hs.1,←Ser.value_eq (d.real_mem hx)] at hv
  refine ⟨hv.1,fun y ↦ ⟨fun hp ↦ C.unique hl hp hv.2,?_⟩⟩
  rintro rfl
  exact hv.2

/-- Formula (5.3) with both analytic marking functions retained. -/
theorem Coordinates.power_marked (C : Coordinates X o ρ.val U)
    (hi : Irrational ρ.val) {k : NNReal} (hl : LipschitzOnWith k X U) (m n : Marking) :
    ∃ (d : Core) (Q : Ser ρ.grid d ℂ) (h : Algebra.InChamber (Ser.radial Q)) (c : ℝ),
      d.κ = 1/ρ.lower ∧ h.expansion 0 = 0 ∧ 0 < c ∧
      ∀ s ∈ Ioo 0 (Real.exp (-d.L)), let q := Ser.radial Q (fun _ ↦ s)
        q.im = 0 ∧ ∀ v, (∃ y, C.Passes (m.toFun s) y ∧ n.toFun y = v) ↔
          v = c * s^ρ.val * (1+q.re) := by
  obtain ⟨d,Q,c,hκ,hc,hz,he⟩ := C.marked_passage hi m n
  have hg := Ser.inChamber Q ρ.grid_fg
  refine ⟨d,Q,hg,c,hκ,(Ser.radial_expansion Q hg 0).trans hz,hc,?_⟩
  intro s hs
  have hx := logarithmic hs
  have hv := he (-Real.log s) hx
  rw [neg_neg,Real.exp_log hs.1,as_power hs.1,←Ser.value_eq (d.real_mem hx)] at hv
  obtain ⟨hi,y,hy,heq⟩ := hv
  refine ⟨hi,fun v ↦ ⟨?_,?_⟩⟩
  · rintro ⟨z,hz,rfl⟩
    rw [C.unique hl hz hy]
    exact heq
  · rintro rfl
    exact ⟨y,hy,heq⟩

/-- Proposition 5.1 on the two adapted sections, with arbitrary positive
real analytic markings. The scale is arbitrary below a positive upper
bound. The tangent frame prescribes the sector and the solutions stay
inside the given neighborhood. -/
theorem irrational_passage (e : Eigenframe X o a b) (hρ : ρ.val = b/a) (hi : Irrational ρ.val) (hU : U ∈ 𝓝 o) :
    ∃ V ∈ 𝓝 o, V ⊆ U ∧ ∃ R > 0, ∀ r : ℝ, 0 < r → r < R →
      ∃ C : Coordinates X o ρ.val V,
        HasFDerivAt C.lift (r • e.basis.toContinuousLinearMap) 0 ∧
        (∃ (d : Core) (Q : Ser ρ.grid d ℂ) (h : Algebra.InChamber (Ser.radial Q)),
          d.κ = 1/ρ.lower ∧ h.expansion 0 = 0 ∧ ‖Q‖ ≤ C.data.δ ∧
          ∀ s ∈ Ioo 0 (Real.exp (-d.L)), let q := Ser.radial Q (fun _ ↦ s)
            q.im = 0 ∧ ∀ y, C.Passes s y ↔ y = s^ρ.val * (1+q.re)) ∧
        (∀ m n : Marking,
          ∃ (d : Core) (Q : Ser ρ.grid d ℂ) (h : Algebra.InChamber (Ser.radial Q)) (c : ℝ),
            d.κ = 1/ρ.lower ∧ h.expansion 0 = 0 ∧ 0 < c ∧
            ∀ s ∈ Ioo 0 (Real.exp (-d.L)), let q := Ser.radial Q (fun _ ↦ s)
              q.im = 0 ∧ ∀ v, (∃ y, C.Passes (m.toFun s) y ∧ n.toFun y = v) ↔
                v = c * s^ρ.val * (1+q.re)) := by
  obtain ⟨k,W,hW,hl⟩ := (e.analytic.contDiffAt (n := 1)).exists_lipschitzOnWith
  have hv := inter_mem hU hW
  obtain ⟨R,hR,h⟩ := e.coordinates hρ hv
  refine ⟨U ∩ W,hv,inter_subset_left,R,hR,?_⟩
  intro r hr hr'
  obtain ⟨C,hd⟩ := h r hr hr'
  exact ⟨C,hd,C.power_passage hi (hl.mono inter_subset_right),C.power_marked hi (hl.mono inter_subset_right)⟩

end Dulac.Saddle
