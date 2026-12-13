module

public import Dulac.Node.Compare
public import Dulac.Algebra.AnalyticFamily
public import Dulac.Algebra.Contract

@[expose] public section

/-!
# Analyticity of the normalization in both variables

On the common wedge the sequence of coefficients is analytic
with values in a supremum norm space. Evaluation of its ordinary
series in the second variable is an analytic operator-valued map.
-/

noncomputable section

open Filter Topology Metric
open scoped BoundedContinuousFunction

namespace Dulac.Node

def series (q : ℕ → ℂ) (y : ℂ) := ∑' n, q n * y ^ n

def slopes (q : ℕ → ℂ) (n : ℕ) := (↑(n + 1) : ℂ) * q (n + 1)

abbrev Seq := ℕ →ᵇ ℂ
abbrev eval (n : ℕ) : Seq →L[ℂ] ℂ := BoundedContinuousFunction.evalCLM ℂ n

theorem norm_eval (n : ℕ) : ‖eval n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => ?_
  simpa using q.norm_coe_le_norm n

def sumOp (y : ℂ) : Seq →L[ℂ] ℂ := ∑' n, y ^ n • eval n

def geo (n : ℕ) := (1 / 2 : ℝ) ^ n

theorem summable_geo : Summable geo := summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem bound_op (n : ℕ) {y : ℂ} (hy : ‖y‖ ≤ 1 / 2) : ‖y ^ n • eval n‖ ≤ geo n := by
  rw [norm_smul, norm_pow]
  exact (mul_le_of_le_one_right (by positivity) (norm_eval n)).trans (pow_le_pow_left₀ (norm_nonneg _) hy n)

theorem analytic_sumOp {y : ℂ} (hy : ‖y‖ < 1 / 2) : AnalyticAt ℂ sumOp y := by
  have hd : DifferentiableOn ℂ sumOp (ball 0 (1 / 2)) :=
    Complex.differentiableOn_tsum_of_summable_norm (F := fun n y => y ^ n • eval n) summable_geo (fun _ => by fun_prop) isOpen_ball
      (fun n _ h => bound_op n (mem_ball_zero_iff.mp h).le)
  exact hd.analyticOnNhd isOpen_ball _ (mem_ball_zero_iff.mpr hy)

theorem sumOp_apply (q : Seq) {y : ℂ} (hy : ‖y‖ ≤ 1 / 2) : sumOp y q = series q y := by
  have hs := summable_geo.of_norm_bounded fun n => bound_op n hy
  have he := (ContinuousLinearMap.apply ℂ ℂ q).map_tsum hs
  change sumOp y q = _ at he
  rw [he]
  exact tsum_congr fun n => mul_comm _ _

namespace Data

variable (D : Data)

def raw (x : ℂ) : Seq := by
  classical
  exact if hx : x ∈ D.A.common then BoundedContinuousFunction.ofNormedAddCommGroup
    (fun i => D.coeff i x) continuous_of_discreteTopology 2 (fun n => D.norm_coeff n hx) else 0

theorem raw_apply {x : ℂ} (hx : x ∈ D.A.common) (n : ℕ) : D.raw x n = D.coeff n x := by
  rw [raw, dite_eq_left hx]
  rfl

theorem analytic_raw {x : ℂ} (hx : x ∈ D.A.common) : AnalyticAt ℂ D.raw x := by
  have he : Algebra.Norming eval := fun _ _ hC he => (BoundedContinuousFunction.norm_le hC).mpr he
  refine he.analyticAt (M := 2) D.A.isOpen_common ?_ ?_ hx
  · intro n
    exact (D.solution n).diff.congr fun y hy => D.raw_apply hy n
  · intro n y hy
    change ‖D.raw y n‖ ≤ _
    rw [D.raw_apply hy]
    exact D.norm_coeff n hy

def phi (x y : ℂ) := series (fun n => D.coeff n x) y

theorem analytic_phi {z : ℂ × ℂ} (hx : z.1 ∈ D.A.common) (hy : ‖z.2‖ < 1 / 2) :
    AnalyticAt ℂ (Function.uncurry D.phi) z := by
  have h₁ : AnalyticAt ℂ (fun z : ℂ × ℂ => sumOp z.2) z := (analytic_sumOp hy).comp analyticAt_snd
  have h₂ : AnalyticAt ℂ (fun z : ℂ × ℂ => D.raw z.1) z := (D.analytic_raw hx).comp analyticAt_fst
  let F := ContinuousLinearMap.id ℂ (Seq →L[ℂ] ℂ)
  have ha : AnalyticAt ℂ (fun x : (Seq →L[ℂ] ℂ) × Seq => x.1 x.2) (sumOp z.2, D.raw z.1) :=
    ContinuousLinearMap.analyticAt_bilinear F (sumOp z.2, D.raw z.1)
  have h : AnalyticAt ℂ (fun z : ℂ × ℂ => sumOp z.2 (D.raw z.1)) z :=
    ha.comp (f := fun z : ℂ × ℂ => (sumOp z.2, D.raw z.1)) (h₁.prod h₂)
  apply h.congr
  filter_upwards [continuousAt_fst.eventually (D.A.isOpen_common.mem_nhds hx),
    continuousAt_snd.norm.eventually (gt_mem_nhds hy)] with w hw hv
  rw [sumOp_apply _ hv.le, show ⇑(D.raw w.1) = fun n => D.coeff n w.1 from funext (D.raw_apply hw)]
  rfl

end Data
end Dulac.Node
