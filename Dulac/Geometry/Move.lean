module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Moving a point in a connected open set

This is used to move a zero outside a bounded region while keeping an
entire periodic orbit fixed. Only continuous injections are needed.
-/

namespace Dulac.Geometry

open Set Function Metric Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def CanMove (U : Set E) (x y : E) : Prop :=
  ∃ f : E → E, Continuous f ∧ Injective f ∧ EqOn f id Uᶜ ∧ f x = y

variable {U : Set E} {x y z : E}

omit [NormedSpace ℝ E] in
theorem CanMove.trans (h : CanMove U x y) (k : CanMove U y z) : CanMove U x z := by
  obtain ⟨f, hf, hfi, hfo, rfl⟩ := h
  obtain ⟨g, hg, hgi, hgo, rfl⟩ := k
  exact ⟨g ∘ f, hg.comp hf, hgi.comp hfi,
    fun a ha => (congrArg g (hfo ha)).trans (hgo ha), rfl⟩

theorem canMove_ball {r : ℝ} (hy : y ∈ ball x r) (hU : ball x r ⊆ U) : CanMove U x y := by
  have hd : dist y x < r := hy
  have hr : 0 < r := dist_nonneg.trans_lt hd
  let b : E → ℝ := fun u => max (r - dist u x) 0
  let w := r⁻¹ • (y - x)
  have hw : ‖w‖ < 1 := by
    rw [show ‖w‖ = r⁻¹ * dist y x by simp [w, norm_smul, abs_of_pos hr, dist_eq_norm]]
    rw [← div_eq_inv_mul, div_lt_one hr]
    exact hd
  have hl : LipschitzWith 1 b := by
    apply LipschitzWith.max_const
    apply LipschitzWith.of_dist_le_mul
    intro u v
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    rw [abs_le]
    constructor <;> linarith [dist_triangle u v x, dist_triangle v u x, dist_comm u v]
  let f := fun u => u + b u • w
  refine ⟨f, continuous_id.add (hl.continuous.smul continuous_const), ?_, ?_, ?_⟩
  · intro u v he
    by_contra hn
    have hd' := dist_pos.mpr hn
    have he' : u - v = (b v - b u) • w := by
      rw [sub_smul, sub_eq_sub_iff_add_eq_add]
      simpa [f, add_comm] using he
    have hb : |b v - b u| ≤ dist u v := by
      simpa [Real.dist_eq, dist_comm v u] using hl.dist_le_mul v u
    have : dist u v < dist u v := calc
      _ = |b v - b u| * ‖w‖ := by rw [dist_eq_norm, he', norm_smul, Real.norm_eq_abs]
      _ ≤ dist u v * ‖w‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      _ < dist u v := mul_lt_of_lt_one_right hd' hw
    exact lt_irrefl _ this
  · intro a ha
    have hda : r ≤ dist a x := le_of_not_gt fun h => ha (hU h)
    simp [f, b, max_eq_right (sub_nonpos.mpr hda)]
  · simp [f, b, hr.le, w, smul_smul, hr.ne']

theorem canMove_of_preconnected (hU : IsOpen U) (hc : IsPreconnected U)
    (hx : x ∈ U) (hy : y ∈ U) : CanMove U x y := by
  refine hc.induction₂' (CanMove U) ?_ (fun _ _ _ _ _ _ h k => h.trans k) hx hy
  intro a ha
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU a ha
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a (half_pos hr))] with u hu
  have hd : dist u a < r/2 := hu
  refine ⟨canMove_ball (hd.trans (half_lt_self hr)) hsub, canMove_ball (r := r/2) ?_ ?_⟩
  · simpa [dist_comm] using hu
  · intro v hv
    apply hsub
    have h : dist v u < r/2 := hv
    change dist v a < r
    linarith [dist_triangle v u a]

end Dulac.Geometry
