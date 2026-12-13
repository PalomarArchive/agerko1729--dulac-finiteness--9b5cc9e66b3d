module

public import Dulac.Recovery.FiniteGrid
public import Dulac.Recovery.Product
public import Dulac.Recovery.Trace
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

/-!
# Power series on a scalar winding core

The ordinary scalar Taylor series may be evaluated in the pure-power
closure whenever its majorant converges at the supremum norm.
-/

noncomputable section

open Filter Topology
open scoped BoundedContinuousFunction

namespace Dulac.Recovery.Ser

variable {G : Grid} (hg : G.FG) {d : Core}

include hg

lemma one_mem : (1 : d.domain →ᵇ ℂ) ∈ Ser G d ℂ := by
  have he : (term ℂ d hg.zero_mem 1).val = 1 := by
    ext T
    change point G d ℂ T (term ℂ d hg.zero_mem 1) = 1
    simp
  rw [← he]; exact Subtype.property _

lemma pow_mem (f : Ser G d ℂ) (n : ℕ) : f.val^n ∈ Ser G d ℂ := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem hg
  | succ n ih =>
    rw [pow_succ]
    exact mul_mem (fun _ ha _ hb ↦ hg.add_mem ha hb) ⟨_,ih⟩ f

lemma series (f : Ser G d ℂ) (a : ℕ → ℂ) {r : ℝ} (hr : ‖f‖ ≤ r)
    (h : Summable (fun n ↦ ‖a n‖ * r^n)) :
    ∃ g : Ser G d ℂ, ∀ z : d.domain,
      HasSum (fun n ↦ a n * (point G d ℂ z f)^n) (point G d ℂ z g) := by
  let p (n : ℕ) : Ser G d ℂ := ⟨f.val^n,pow_mem hg f n⟩
  have hu (n : ℕ) : ‖p n‖ ≤ r^n := by
    apply (BoundedContinuousFunction.norm_le (pow_nonneg ((norm_nonneg _).trans hr) _)).mpr
    intro z
    change ‖(f.val^n) z‖ ≤ _
    rw [BoundedContinuousFunction.pow_apply,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_point_le _ f).trans hr) n
  have hs : Summable (fun n ↦ a n • p n) := by
    refine Summable.of_norm_bounded h fun n ↦ ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hu n) (norm_nonneg _)
  refine ⟨_,fun z ↦ ((point G d ℂ z).hasSum hs.hasSum).congr_fun fun n ↦ ?_⟩
  rw [map_smul]
  change _ = a n * (f.val^n) z
  rw [BoundedContinuousFunction.pow_apply]
  rfl

lemma exp (f : Ser G d ℂ) :
    ∃ g : Ser G d ℂ, ∀ z, point G d ℂ z g = Complex.exp (point G d ℂ z f) := by
  have h : Summable (fun n : ℕ ↦ ‖(n.factorial:ℂ)⁻¹‖ * ‖f‖^n) := by
    simpa only [norm_inv,Complex.norm_natCast,div_eq_mul_inv,mul_comm]
      using NormedSpace.expSeries_div_summable ‖f‖
  obtain ⟨g,hg'⟩ := series hg f (fun n ↦ (n.factorial:ℂ)⁻¹) le_rfl h
  refine ⟨g,fun z ↦ (hg' z).unique ?_⟩
  simpa only [Complex.exp_eq_exp_ℂ,div_eq_mul_inv,mul_comm]
    using NormedSpace.expSeries_div_hasSum_exp (point G d ℂ z f)

/-- Analytic functional calculus at zero, for a real-analytic outer
function. Its complex extension is supplied by the same Taylor series. -/
theorem analytic_zero {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ r > (0:ℝ), ∀ (d : Core) (g : Ser G d ℂ), ‖g‖ ≤ r →
      ∃ u : Ser G d ℂ, ∀ (z : d.domain) (y : ℝ),
        point G d ℂ z g = (y:ℂ) → point G d ℂ z u = (f y : ℂ) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (hasFPowerSeriesAt_iff.mp hp)
  have hh (y : ℝ) (hy : ‖y‖ ≤ r/2) : HasSum (fun n ↦ p.coeff n * y^n) (f y) := by
    simpa [smul_eq_mul,mul_comm] using h (show dist y 0 < r by
      rw [dist_zero_right]; exact hy.trans_lt (half_lt_self hr))
  have hs := (hh (r/2) (by rw [Real.norm_of_nonneg (half_pos hr).le])).summable.norm
  have hs' : Summable (fun n ↦ ‖(p.coeff n : ℂ)‖ * (r/2)^n) := by
    simpa only [Complex.norm_real,norm_mul,norm_pow,Real.norm_of_nonneg (half_pos hr).le] using hs
  refine ⟨r/2,half_pos hr,fun d g he ↦ ?_⟩
  obtain ⟨u,hu⟩ := series hg g _ he hs'
  refine ⟨u,fun z y hy ↦ ?_⟩
  have hm := (norm_point_le z g).trans he
  rw [hy,Complex.norm_real] at hm
  refine (hu z).unique ?_
  rw [hy]
  simpa using Complex.ofRealCLM.hasSum (hh y hm)

end Dulac.Recovery.Ser
