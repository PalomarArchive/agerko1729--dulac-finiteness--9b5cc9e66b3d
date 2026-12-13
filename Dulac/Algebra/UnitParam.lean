module

public import Dulac.Algebra.ParamShift

@[expose] public section

/-!
# A complex parameter for real unit changes

The output restricts to the requested substitution wherever the
parameter is real. Its complex extension is independent of the
direction as a germ on a product neighbourhood.
-/

noncomputable section

open Filter Topology
open scoped NNReal

namespace Dulac.Algebra

variable {n : ℕ}

def unitShift (z : ℂ) : CPoint n := fun _ => -Complex.log (1 + z)

theorem analytic_unitShift : AnalyticAt ℂ (unitShift (n := n)) 0 :=
  analyticAt_pi_iff.mpr fun _ => ((analyticAt_const.add analyticAt_id).clog (by simp)).neg

def unitInput (x : Point n) (z : ℂ) : Point n := fun i => x i * (1 + z.re)

theorem joint_unit_pos : ∀ᶠ x in joint n, 0 < 1 + x.2.re := by
  have h : Tendsto (fun x : Point n × ℂ => 1 + x.2.re) (joint n) (𝓝 1) := by
    simpa using ((Complex.continuous_re.tendsto 0).comp
      (show Tendsto Prod.snd (joint n) (𝓝 (0 : ℂ)) from tendsto_snd)).const_add 1
  exact h.eventually (lt_mem_nhds zero_lt_one)

theorem tendsto_unitInput : Tendsto (fun x => unitInput x.1 x.2) (joint n) (orthant n) := by
  refine tendsto_orthant_iff.mpr ⟨?_, tendsto_pi_nhds.mpr fun i => ?_⟩
  · filter_upwards [tendsto_fst.eventually (eventually_pos n), joint_unit_pos] with x hx hz i
    exact mul_pos (hx i) hz
  have h : Tendsto (fun x : Point n × ℂ => 1 + x.2.re) (joint n) (𝓝 (1 + (0 : ℂ).re)) :=
    ((Complex.continuous_re.tendsto 0).comp tendsto_snd).const_add 1
  simpa [unitInput] using ((tendsto_coord i).comp tendsto_fst).mul h

theorem coords_unitInput (d x : Point n) (z : ℂ) (hx : ∀ i, 0 < x i) (hz : 0 < 1 + z.re) (hi : z.im = 0) :
    Region.coords d x + unitShift z = Region.coords d (unitInput x z) := by
  have he : 1 + z = ((1 + z.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hi]
  funext i
  simp only [Pi.add_apply, unitShift, he, ← Complex.ofReal_log hz.le]
  apply Complex.ext
  · change -Real.log (x i) + -Real.log (1 + z.re) = -Real.log (x i * (1 + z.re))
    rw [Real.log_mul (hx i).ne' hz.ne', neg_add]
  · simp [Region.coords]

theorem ChamberData.Represents.unit_param {D : ChamberData n} {f : Point n → ℂ}
    (hf : D.Represents f) {d : Point n} (hd : d ∈ box n D.ε) :
    ∃ (A : Region n) (r : ℝ) (q : Param A D.grids r), D.Matches A ∧ (q.term 1).full 0 0 = 0 ∧
      ∀ᶠ x in joint n, x.2.im = 0 → q.values d x.1 x.2 = f (unitInput x.1 x.2) := by
  obtain ⟨A, r, p, hm, hp⟩ := hf d hd
  have hz : unitShift 0 = ofR (0 : Point n) := by funext i; simp [unitShift]
  obtain ⟨s, hs, h⟩ := Region.translation_parameter p.wide analytic_unitShift hz
  let q := h.parameter p hs
  have ha := (hm.translated 0).admissible hd q.wide
  refine ⟨_, _, q, hm.translated 0, h.derivative_constant _ _, ?_⟩
  filter_upwards [tendsto_fst.eventually ((A.translated 0).eventually_common ha), joint_radius hs,
    tendsto_fst.eventually (eventually_pos n), joint_unit_pos, tendsto_unitInput.eventually hp]
    with x hT hsmall hx hpos he hi
  change q.value _ _ = _
  rw [h.value_parameter p hs hT hsmall, coords_unitInput d x.1 x.2 hx hpos hi]
  exact he

theorem InChamber.shift_unit {f : Point n → ℂ} (hf : InChamber f) :
    ∃ F : Point n → ℂ → ℂ, InParam F ∧
      (∀ᶠ x in joint n, x.2.im = 0 → F x.1 x.2 = f (unitInput x.1 x.2)) ∧
      Tendsto (fun x => deriv (F x) 0) (orthant n) (𝓝 0) := by
  obtain ⟨D, hD⟩ := hf
  obtain ⟨A, r, p, hm, hz, hp⟩ := hD.unit_param D.center_mem
  have ha := hm.admissible D.center_mem p.wide
  refine ⟨p.values D.center, ⟨D, fun d hd => ?_⟩, hp, ?_⟩
  · obtain ⟨B, s, q, hm, _, hq⟩ := hD.unit_param hd
    refine ⟨B, s, q, hm, q.eq_of_real p (hm.admissible hd q.wide) ha ?_⟩
    filter_upwards [hp, hq] with x hx hy hi
    exact (hy hi).trans (hx hi).symm
  have ht := (p.term 1).tendsto_values ha
  rw [hz] at ht
  refine ht.congr' ?_
  filter_upwards [A.eventually_common ha] with x hx
  exact (p.hasDerivAt hx).deriv.symm

end Dulac.Algebra
