module

public import Dulac.Saddle.Trajectory

@[expose] public section

/-!
# Passage theorem for a prepared irrational saddle

Given the Taylor data of (5.5) after rescaling, there is a single
relative correction in the pure-power closure on a winding core.
For every sufficiently small positive entry, a solution of the
original-time differential equation reaches the exit section for the
first time with precisely this correction.
-/

noncomputable section

open Set Dulac.Recovery

namespace Dulac.Saddle.Prepared

variable (h : Prepared) (ρ : Ratio) {d : Core} (hd : 1 ≤ d.κ * ρ.lower)
  {v : Functions d} {x : ℝ} (hx : d.L < x)

lemma correction_bound (hv : ‖v‖ ≤ h.δ) (u : ℝ) : |correction v hx u| ≤ h.δ :=
  (Complex.abs_re_le_norm _).trans ((v.norm_coe_le_norm _).trans hv)

lemma correction_zero (he : v = h.picard ρ hd v) : correction v hx 0 = 0 := by
  rw [correction,curve,he,picard,integrate_apply]
  have hu : (clamp 0).val = 0 := congrArg Subtype.val (clamp_eq ⟨0,by simp⟩)
  rw [hu,intervalIntegral.integral_same]
  exact Complex.zero_re

lemma orbit_bound (hv : ‖v‖ ≤ h.δ) {u : ℝ} (hu : u ∈ Time) :
    0 < (orbit ρ v hx u).1 ∧ (orbit ρ v hx u).1 ≤ 1 ∧
    0 < (orbit ρ v hx u).2 ∧ (orbit ρ v hx u).2 ≤ 1+h.δ := by
  have hp := d.Lpos.trans hx
  have ha := abs_le.mp (h.correction_bound hx hv u)
  have hb : 0 < 1+correction v hx u := by linarith [h.small]
  have hy : Y ρ x u ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := mul_nonneg (mul_nonneg ρ.pos.le hu.1) hp.le
    linarith)
  refine ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr ?_,mul_pos (Real.exp_pos _) hb,?_⟩
  · have := mul_nonneg (sub_nonneg.mpr hu.2) hp.le; linarith
  · exact (mul_le_of_le_one_left hb.le hy).trans (add_le_add_right ha.2 1)

lemma time_scale (hx : d.L < x) : MapsTo (fun t : ℝ ↦ t/x) (Icc 0 x) Time := by
  have hp := d.Lpos.trans hx
  exact fun _ ht ↦ ⟨div_nonneg ht.1 hp.le,(div_le_one hp).mpr ht.2⟩

/-- A positive first exit orbit in physical time. The existential trajectory
can be used independently of the continuation of the field off the rectangle. -/
def Passes (x y : ℝ) : Prop :=
  ∃ γ : ℝ → ℝ × ℝ, γ 0 = (Real.exp (-x),1) ∧ γ x = (1,y) ∧
    (∀ t ∈ Icc 0 x, HasDerivWithinAt γ (h.field ρ (γ t)) (Icc 0 x) t ∧
      0 < (γ t).1 ∧ (γ t).1 ≤ 1 ∧ 0 < (γ t).2 ∧ (γ t).2 ≤ 1+h.δ) ∧
    (∀ t ∈ Ico 0 x, (γ t).1 < 1)

lemma passes_fixed (hm : RealValues v) (hv : ‖v‖ ≤ h.δ) (he : v = h.picard ρ hd v) :
    h.Passes ρ x (Real.exp (-ρ.val*x)*(1+correction v hx 1)) := by
  have hp := d.Lpos.trans hx
  let γ := fun t : ℝ ↦ orbit ρ v hx (t/x)
  refine ⟨γ,?_,?_,?_,?_⟩
  · simp [γ,orbit,X,Y,h.correction_zero ρ hd hx he]
  · simp [γ,hp.ne',orbit,X,Y]
  · intro t ht
    have hu := time_scale hx ht
    refine ⟨?_,h.orbit_bound ρ hx hv hu⟩
    have hj := (h.orbit_deriv ρ hd hx hm hv he hu).scomp t
      ((hasDerivAt_id t).div_const x).hasDerivWithinAt (time_scale hx)
    rwa [smul_smul,one_div,inv_mul_cancel₀ hp.ne',one_smul] at hj
  · intro t ht
    apply Real.exp_lt_one_iff.mpr
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr ((div_lt_one hp).mpr ht.2))) hp

/-- Equation (5.2) and the actual passage for a prepared field.
`Q` lies in the full winding-core closure, without an arithmetic
condition beyond irrationality. -/
theorem passage (hi : Irrational ρ.val) : ∃ (d : Core) (Q : Ser ρ.grid d ℂ),
    d.κ = 1/ρ.lower ∧ Ser.coeff ρ.grid d ℂ 0 Q = 0 ∧ ‖Q‖ ≤ h.δ ∧
    ∀ x (hx : d.L < x),
      let q := Ser.point ρ.grid d ℂ ⟨(x:ℂ),d.real_mem hx⟩ Q
      q.im = 0 ∧ h.Passes ρ x (Real.exp (-ρ.val*x)*(1+q.re)) := by
  obtain ⟨d,hk,hb⟩ := h.exists_core ρ
  have hd : 1 ≤ d.κ * ρ.lower := by rw [hk,one_div,inv_mul_cancel₀ ρ.lower_pos.ne']
  obtain ⟨v,hm,hv,he⟩ := h.fixed ρ hd hi hb
  let Q : Ser ρ.grid d ℂ := ⟨modes.endpoint d v,modes.endpoint_mem hm⟩
  refine ⟨d,Q,hk,h.endpoint_zero ρ hd hv he Q rfl,?_,?_⟩
  · apply (BoundedContinuousFunction.norm_le h.pos.le).mpr
    exact fun z ↦ (v.norm_coe_le_norm (⟨1,by simp⟩,z)).trans hv
  · intro x hx
    let u : Time := ⟨1,by simp⟩
    refine ⟨modes.real hm u hx,?_⟩
    have ht := h.passes_fixed ρ hd hx (fun u _ hu ↦ modes.real hm u hu) hv he
    rw [correction,curve,show clamp 1 = u from clamp_eq u] at ht
    exact ht

end Dulac.Saddle.Prepared
