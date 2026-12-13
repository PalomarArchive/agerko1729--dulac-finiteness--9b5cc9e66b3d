module

public import Dulac.Saddle.Equation
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

/-!
# Picard iteration in the closed span of the modes

The integral equation preserves the closed real span, including for an
infinite Taylor expansion. Small divisors enter the finite primitive
identity but are absent from the estimates for the contraction.
-/

noncomputable section

open Set Filter Topology Dulac.Recovery
open scoped NNReal

namespace Dulac.Saddle.Prepared

variable (h : Prepared) (ρ : Ratio) {d : Core} (hd : 1 ≤ d.κ * ρ.lower)

def picard (v : Functions d) := integrate d (h.rhs ρ hd v)

theorem picard_mem (hi : Irrational ρ.val) {v : Functions d} (hv : ‖v‖ ≤ h.δ) (hm : v ∈ modes ρ d) :
    h.picard ρ hd v ∈ modes ρ d := by
  have ht (i : Index) : integrate d (h.term ρ hd v i) ∈ modes ρ d := by
    rw [term,map_smul]
    exact (modes ρ d).smul_mem _ (integrate_mem hi hd i
      (modes.pow_mem ((modes ρ d).add_mem modes.one_mem hm) _))
  have hs := (h.summable_norm ρ hd hv).of_norm.hasSum
  have hu := (integrate d).hasSum hs
  exact modes.closed.mem_of_tendsto hu
    (Eventually.of_forall fun s ↦ (modes ρ d).sum_mem fun i _ ↦ ht i)

theorem picard_lip {v w : Functions d} (hv : ‖v‖ ≤ h.δ) (hw : ‖w‖ ≤ h.δ) :
    ‖h.picard ρ hd v - h.picard ρ hd w‖ ≤ size ρ d * h.budget * ‖v-w‖ := by
  rw [picard,picard,← map_sub]
  exact (norm_integrate _).trans (h.rhs_lip ρ hd hv hw)

/-- Any closed subset containing zero and preserved near zero by Picard iteration contains the fixed point. -/
theorem fixed_in (hs : size ρ d * h.budget ≤ h.δ/2) {U : Set (Functions d)}
    (hcU : IsClosed U) (hU₀ : 0 ∈ U)
    (hu : ∀ v ∈ U, ‖v‖ ≤ h.δ → h.picard ρ hd v ∈ U) :
    ∃ v : Functions d, v ∈ U ∧ ‖v‖ ≤ h.δ ∧ v = h.picard ρ hd v := by
  let B : Set (Functions d) := {v | v ∈ U ∧ ‖v‖ ≤ h.δ}
  have hclosed : IsClosed B := hcU.inter (isClosed_le continuous_norm continuous_const)
  have hmaps : MapsTo (h.picard ρ hd) B B := by
    rintro v ⟨hm,hv⟩
    exact ⟨hu v hm hv,
      (norm_integrate _).trans ((h.rhs_bound ρ hd hv).trans (hs.trans (half_le_self h.pos.le)))⟩
  have hc : ContractingWith (1/2:ℝ≥0) (hmaps.restrict (h.picard ρ hd) B B) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
    change dist (h.picard ρ hd v.val) (h.picard ρ hd w.val) ≤ (1/2:ℝ) * dist v.val w.val
    rw [dist_eq_norm,dist_eq_norm]
    exact (h.picard_lip ρ hd v.property.2 w.property.2).trans
      (mul_le_mul_of_nonneg_right (by linarith [h.small]) (norm_nonneg _))
  have h₀ : (0 : Functions d) ∈ B := ⟨hU₀,by simpa using h.pos.le⟩
  obtain ⟨v,hv,he,_⟩ := hc.exists_fixedPoint' hclosed.isComplete hmaps h₀ (edist_ne_top _ _)
  exact ⟨v,hv.1,hv.2,he.symm⟩

/-- Irrationality gives a fixed point with a pure-power endpoint. -/
theorem fixed (hi : Irrational ρ.val) (hs : size ρ d * h.budget ≤ h.δ/2) :
    ∃ v : Functions d, v ∈ modes ρ d ∧ ‖v‖ ≤ h.δ ∧ v = h.picard ρ hd v :=
  h.fixed_in ρ hd hs modes.closed (modes ρ d).zero_mem
    (fun _ hm hv ↦ h.picard_mem ρ hd hi hv hm)

theorem fixed_unique (hs : size ρ d * h.budget ≤ h.δ/2) {v w : Functions d}
    (hv : ‖v‖ ≤ h.δ) (hw : ‖w‖ ≤ h.δ)
    (he : v = h.picard ρ hd v) (he' : w = h.picard ρ hd w) : v = w := by
  have hk := h.picard_lip ρ hd hv hw
  rw [← he,← he'] at hk
  by_contra hn
  have hp : 0 < ‖v-w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  exact hk.not_gt (mul_lt_of_lt_one_left hp (by linarith [h.small]))

end Dulac.Saddle.Prepared
