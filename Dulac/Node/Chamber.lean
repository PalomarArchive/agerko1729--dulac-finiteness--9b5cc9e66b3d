module

public import Dulac.Node.Uniform
public import Dulac.Node.Problem
public import Dulac.Summability.Axis

@[expose] public section

/-!
# Recovery on all small positive directions

For each direction we solve the differential equations on a
corresponding invariant wedge. A third wedge contained in both
identifies this solution with the originally selected germ.
-/

noncomputable section

open Filter Topology

namespace Dulac.Node

open Summability

variable {y : ℂ}

theorem Data.has_family (D : Data) (hy : ‖y‖ ≤ 1 / 2) :
    ∃ q : D.Fam, ∀ x ∈ D.A.common, q.value x = D.phi x y := by
  let u := fun n => (D.solution n).scale (y ^ n)
  have hs : Summable (fun n => (u n).cost) := by
    refine Summable.of_nonneg_of_le (fun n => (u n).cost_nonneg) (fun n => ?_) (summable_geo.mul_right 2)
    rw [show (u n).cost = ‖y ^ n‖ * (D.solution n).cost from Family.cost_scale _ _, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hy _) (D.cost_solution _)
      (D.solution n).cost_nonneg (by unfold geo; positivity)
  refine ⟨Family.seriesSum u hs D.grows, fun x hx => ?_⟩
  rw [Family.value_seriesSum _ _ _ hx]
  exact tsum_congr fun n => (Family.value_scale _ _ _).trans (mul_comm _ _)

theorem Data.Refines.phi {D H : Data} (h : D.Refines H) {x : ℂ} (hx : x ∈ D.A.common) (y : ℂ) :
    D.phi x y = H.phi x y :=
  tsum_congr fun n => congrArg (· * y ^ n) (h.agree hx n)

theorem Problem.Matches.inChamber {p : Problem} {D : Data} (h : p.Matches D) (hy : ‖y‖ ≤ 1 / 2) :
    Algebra.InChamber (fun x : Algebra.Point 1 => D.phi (x 0) y) := by
  refine ⟨chart p.k p.rank, Family.chamber p.rank fun d hd => ?_⟩
  obtain ⟨a, ha, ha', he⟩ := exists_slope p.rank hd
  obtain ⟨B, hB, hb, _⟩ := p.exists_data ha ha' 2
  obtain ⟨q, hq⟩ := B.has_family hy
  obtain ⟨H, hd, hb'⟩ := h.common hB
  refine ⟨B.A, B.r, q, hB.rank, he B.A hB.rank hb, ?_⟩
  filter_upwards [H.A.eventually_orthant] with x hx
  exact (hq _ (hb'.subset hx)).trans ((hb'.phi hx y).symm.trans (hd.phi hx y))

theorem Data.phi_limit (D : Data) (hy : ‖y‖ ≤ 1 / 4) :
    Tendsto (fun x : ℝ => D.phi x y) (𝓝[>] 0) (𝓝 y) := by
  apply tendsto_sub_nhds_zero_iff.mp
  exact squeeze_zero_norm' (D.A.eventually_real.mono fun _ hx => D.near hx hy)
    (D.error_tendsto.comp D.A.real_tendsto)

end Dulac.Node
