module

public import Dulac.Saddle.AdaptedPassage
public import Dulac.ReturnMap.Alphabet

@[expose] public section

/-! # First exit of the linearized saddle -/

noncomputable section

open Filter Set Topology Dulac.ReturnMap

namespace Dulac.Saddle
open Axis

lemma Coordinates.linear_passage {X : Point → Point} {o : Point} {U : Set Point} {ρ : ℝ}
    (C : Coordinates X o ρ U)
    (hz : ∀ z : Point, ‖z‖ ≤ 1 → C.data.perturb z.1 z.2 = 0) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    C.Passes s (s^ρ) := by
  let r : Ratio := ⟨ρ,C.ratio_pos⟩
  apply Coordinates.passes_of_prepared (ρ := r) C
  let T := -Real.log s
  have hT : 0 < T := neg_pos.mpr (Real.log_neg hs.1 hs.2)
  let γ (t : ℝ) := (Real.exp (t-T),Real.exp (-ρ*t))
  refine ⟨T,hT,by simpa [T] using Real.exp_log hs.1,γ,by simp [γ],?_,?_,?_⟩
  · rw [Real.rpow_def_of_pos hs.1]
    simp [γ,T,mul_comm]
  · intro t ht
    have hx : 0 < (γ t).1 := Real.exp_pos _
    have hx' : (γ t).1 ≤ 1 := Real.exp_le_one_iff.mpr (sub_nonpos.mpr ht.2)
    have hy : 0 < (γ t).2 := Real.exp_pos _
    have hy' : (γ t).2 ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr C.ratio_pos.le) ht.1)
    have hu : ‖γ t‖ ≤ 1 := by
      rw [Prod.norm_def,Real.norm_of_nonneg hx.le,Real.norm_of_nonneg hy.le]
      exact max_le hx' hy'
    refine ⟨?_,hx,hx',hy,hy'.trans (le_add_of_nonneg_right C.data.pos.le)⟩
    have hd := ((hasDerivAt_id t).sub_const T).exp.prodMk ((hasDerivAt_id t).const_mul (-ρ)).exp
    rw [Prepared.field,hz _ hu,add_zero,mul_one]
    apply HasDerivAt.hasDerivWithinAt
    simpa only [γ,r,id_eq,mul_one,mul_comm (Real.exp (-ρ*t))] using hd
  · exact fun t ht ↦ Real.exp_lt_one_iff.mpr (sub_neg.mpr ht.2)

theorem Coordinates.linear_letter {X : Point → Point} {o : Point} {U : Set Point} {ρ : ℝ}
    (C : Coordinates X o ρ U)
    (hz : ∀ z : Point, ‖z‖ ≤ 1 → C.data.perturb z.1 z.2 = 0) :
    ∃ f, Nonempty (PowerLog f) ∧ ∀ᶠ s in ReturnMap.right, C.Passes s (f s) := by
  refine ⟨fun s ↦ s^ρ,⟨?_⟩,?_⟩
  · exact ⟨ρ,1,1,C.ratio_pos,zero_lt_one,zero_lt_one,fun _ _ ↦ 1,
      Algebra.InParam.lift (Algebra.InChamber.const 1),1,zero_lt_one,
      by simp,by simp⟩
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 from zero_lt_one)] with s hs
    exact C.linear_passage hz hs

end Dulac.Saddle
