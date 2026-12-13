module

public import Dulac.Saddle.Passage
public import Dulac.Recovery.Germ
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section

/-!
# Positive analytic markings

An analytic coordinate change fixing zero with positive derivative
translates the logarithmic variable by a bounded analytic function of
the input. On a smaller core, precomposition by this translation
preserves the pure-power closure.
-/

noncomputable section

open Filter Topology Dulac.Recovery

namespace Dulac.Saddle

structure Marking where
  toFun : ℝ → ℝ
  analytic : AnalyticAt ℝ toFun 0
  zero : toFun 0 = 0
  slope_pos : 0 < deriv toFun 0

namespace Marking

variable (a : Marking)

def unitPart := dslope a.toFun 0

lemma unit_zero : a.unitPart 0 = deriv a.toFun 0 := dslope_same _ _

lemma unit_pos : 0 < a.unitPart 0 := by rw [unit_zero]; exact a.slope_pos

lemma unit_analytic : AnalyticAt ℝ a.unitPart 0 := by
  obtain ⟨p,hp⟩ := a.analytic
  exact ⟨p.fslope,hp.has_fpower_series_dslope_fslope⟩

lemma factor (y : ℝ) : a.toFun y = y * a.unitPart y := by
  simpa [unitPart,a.zero] using (sub_smul_dslope a.toFun 0 y).symm

def shift (y : ℝ) := -Real.log (a.unitPart y)

lemma shift_analytic : AnalyticAt ℝ a.shift 0 := (a.unit_analytic.log a.unit_pos).neg

lemma log_change : ∀ᶠ x : ℝ in atTop,
    a.toFun (Real.exp (-x)) = Real.exp (-(x+a.shift (Real.exp (-x)))) := by
  have hx : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  filter_upwards [(a.unit_analytic.continuousAt.tendsto.comp hx).eventually
    (eventually_gt_nhds a.unit_pos)] with x h
  change 0 < a.unitPart (Real.exp (-x)) at h
  rw [factor,shift,neg_add,neg_neg,Real.exp_add,Real.exp_log h]

end Marking

namespace Ratio

variable (ρ : Ratio)

lemma lift_entry : Lift ρ.grid (1/ρ.lower) (fun x ↦ Real.exp (-x)) := by
  have h : (1:ℝ) ∈ ρ.grid.points := by simpa using ρ.grid_mem 1 0
  simpa using Lift.power (one_div_pos.mpr ρ.lower_pos) h

lemma lift_exit : Lift ρ.grid (1/ρ.lower) (fun x ↦ Real.exp (-ρ.val*x)) :=
  Lift.power (one_div_pos.mpr ρ.lower_pos) (by simpa using ρ.grid_mem 0 1)

lemma lift_const (a : ℝ) : Lift ρ.grid (1/ρ.lower) (fun _ ↦ a) :=
  Lift.const ρ.grid_fg (one_div_pos.mpr ρ.lower_pos) a

/-- A positive passage with a relative factor having a nonzero limit. -/
def Shape (R : ℝ → ℝ → Prop) : Prop :=
  ∃ (A : ℝ → ℝ) (c : ℝ), Lift ρ.grid (1/ρ.lower) A ∧ 0 < c ∧
    Tendsto A atTop (𝓝 c) ∧ ∀ᶠ x : ℝ in atTop, R (Real.exp (-x)) (Real.exp (-ρ.val*x)*A x)

lemma shape_input {R : ℝ → ℝ → Prop} (h : ρ.Shape R) (a : Marking) :
    ρ.Shape (fun s y ↦ R (a.toFun s) y) := by
  obtain ⟨A,c,hA,hc,ht,he⟩ := h
  let s := fun x : ℝ ↦ Real.exp (-x)
  have hs : Tendsto s atTop (𝓝 0) := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  let g := a.shift ∘ s
  let u := fun x : ℝ ↦ x + g x
  have hg := ρ.lift_entry.analytic hs a.shift_analytic ρ.grid_fg
  have hu : Tendsto u atTop atTop := Lift.shift_tendsto (a.shift_analytic.continuousAt.tendsto.comp hs)
  let k := fun t : ℝ ↦ Real.exp (-ρ.val*a.shift t)
  have hk : AnalyticAt ℝ k 0 := (analyticAt_const.mul a.shift_analytic).rexp
  have hl := ρ.lift_entry.analytic hs hk ρ.grid_fg
  refine ⟨fun x ↦ k (s x) * A (u x),k 0*c,
    hl.mul (hA.shift hg ρ.grid_fg) ρ.grid_fg,mul_pos (Real.exp_pos _) hc,
    (hk.continuousAt.tendsto.comp hs).mul (ht.comp hu),?_⟩
  filter_upwards [hu.eventually he,a.log_change] with x hx hy
  rw [hy]
  change R (Real.exp (-u x)) (Real.exp (-ρ.val*x)*(k (s x)*A (u x)))
  rw [← mul_assoc,show k (s x) = Real.exp (-ρ.val*g x) from rfl,← Real.exp_add,← mul_add]
  exact hx

lemma shape_output {R : ℝ → ℝ → Prop} (h : ρ.Shape R) (a : Marking) :
    ρ.Shape (fun s t ↦ ∃ y, R s y ∧ a.toFun y = t) := by
  obtain ⟨A,c,hA,hc,ht,he⟩ := h
  let Y := fun x : ℝ ↦ Real.exp (-ρ.val*x)*A x
  have hY : Lift ρ.grid (1/ρ.lower) Y := ρ.lift_exit.mul hA ρ.grid_fg
  have hy : Tendsto Y atTop (𝓝 0) := by
    simpa only [zero_mul,Function.comp_apply,id_eq,Y] using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos ρ.pos))).mul ht
  refine ⟨fun x ↦ A x * a.unitPart (Y x),c*a.unitPart 0,
    hA.mul (hY.analytic hy a.unit_analytic ρ.grid_fg) ρ.grid_fg,mul_pos hc a.unit_pos,
    ht.mul (a.unit_analytic.continuousAt.tendsto.comp hy),?_⟩
  filter_upwards [he] with x hx
  refine ⟨Y x,hx,?_⟩
  rw [a.factor,mul_assoc]

/-- Normalize to constant one plus a correction of zero trace. -/
lemma normalized {R : ℝ → ℝ → Prop} (h : ρ.Shape R) :
    ∃ (d : Core) (Q : Ser ρ.grid d ℂ) (c : ℝ),
      d.κ = 1/ρ.lower ∧ 0 < c ∧ Ser.coeff ρ.grid d ℂ 0 Q = 0 ∧
      ∀ x (hx : d.L < x), let q := Ser.point ρ.grid d ℂ ⟨(x:ℂ),d.real_mem hx⟩ Q
        q.im = 0 ∧ R (Real.exp (-x)) (c * Real.exp (-ρ.val*x) * (1+q.re)) := by
  obtain ⟨A,c,hA,hc,ht,he⟩ := h
  let q := fun x ↦ c⁻¹*A x + (-1)
  have hq : Lift ρ.grid (1/ρ.lower) q :=
    ((ρ.lift_const c⁻¹).mul hA ρ.grid_fg).add (ρ.lift_const (-1))
  have hlim : Tendsto q atTop (𝓝 0) := by
    simpa only [inv_mul_cancel₀ hc.ne',add_neg_cancel] using (ht.const_mul c⁻¹).add_const (-1)
  obtain ⟨d,P,hk,hP⟩ := hq
  obtain ⟨L,hL⟩ := eventually_atTop.mp (hP.and he)
  let e := d.deepen L
  have hm : e.domain ⊆ d.domain := d.deepen_subset L
  let Q := Ser.transport (ContinuousLinearMap.id ℂ ℂ) (Set.Subset.refl _) hm P
  refine ⟨e,Q,c,hk,hc,by simpa using (hP.restrict hm).trace hlim,?_⟩
  intro x hx
  obtain ⟨hx',hR⟩ := hL x ((le_max_right d.L L).trans hx.le)
  have hu : Ser.point ρ.grid e ℂ ⟨(x:ℂ),e.real_mem hx⟩ Q = (q x : ℂ) := by
    unfold Q
    rw [Ser.point_transport,ContinuousLinearMap.id_apply,← Ser.value_eq (hm (e.real_mem hx))]
    exact hx'
  simp only [hu,Complex.ofReal_im,Complex.ofReal_re,true_and]
  rw [show c*Real.exp (-ρ.val*x)*(1+q x) = Real.exp (-ρ.val*x)*A x by
    dsimp [q]; field_simp; ring]
  exact hR

end Ratio
namespace Prepared

variable (h : Prepared) (ρ : Ratio)

/-- Change from logarithmic to entry coordinates. -/
def passageRelation (s y : ℝ) : Prop := ∃ x > 0, Real.exp (-x) = s ∧ h.Passes ρ x y

lemma shape (hi : Irrational ρ.val) : ρ.Shape (h.passageRelation ρ) := by
  obtain ⟨d,Q,hk,hzero,_,he⟩ := h.passage ρ hi
  let q := fun x : ℝ ↦ (Ser.value Q x).re
  have hh : Represents Q q := by
    filter_upwards [eventually_gt_atTop d.L] with x hx
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im,Ser.value_eq (d.real_mem hx)] using (he x hx).1
  have hlim : Tendsto q atTop (𝓝 0) := by
    have ha := (Complex.continuous_re.tendsto _).comp hh.limit
    rwa [hzero] at ha
  refine ⟨fun x ↦ 1+q x,1,(ρ.lift_const 1).add ⟨d,Q,hk,hh⟩,zero_lt_one,?_,?_⟩
  · simpa using hlim.const_add 1
  · filter_upwards [eventually_gt_atTop d.L] with x hx
    refine ⟨x,d.Lpos.trans hx,rfl,?_⟩
    simpa only [q,Ser.value_eq (d.real_mem hx)] using (he x hx).2

/-- Equation (5.3) for the prepared field between arbitrary positive
real-analytic markings. Both marking functions are retained exactly. -/
theorem marked_passage (hi : Irrational ρ.val) (a b : Marking) :
    ∃ (d : Core) (Q : Ser ρ.grid d ℂ) (c : ℝ),
      d.κ = 1/ρ.lower ∧ 0 < c ∧ Ser.coeff ρ.grid d ℂ 0 Q = 0 ∧
      ∀ x (hx : d.L < x), let q := Ser.point ρ.grid d ℂ ⟨(x:ℂ),d.real_mem hx⟩ Q
        q.im = 0 ∧ ∃ y, h.passageRelation ρ (a.toFun (Real.exp (-x))) y ∧
          b.toFun y = c * Real.exp (-ρ.val*x) * (1+q.re) :=
  ρ.normalized (ρ.shape_output (ρ.shape_input (h.shape ρ hi) a) b)

end Prepared

end Dulac.Saddle
