module

public import Dulac.Saddle.Axis
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-!
# Bivariate Taylor series

A formal multilinear series need not be symmetric. Expand its entries
in the two coordinate directions and group the resulting terms by
bidegree. The factor `2^n` from this expansion is absorbed by halving
the convergence radius.
-/

noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace Dulac.Saddle.Taylor
open Axis

abbrev Series := FormalMultilinearSeries ℝ Point ℝ

abbrev Term := Σ n : ℕ, Finset (Fin n)

def index (s : Term) : ℕ × ℕ := (s.2.card,s.2ᶜ.card)

def expanded (p : Series) (z : Point) (s : Term) :=
  p s.1 (s.2.piecewise (fun _ ↦ (z.1,0)) (fun _ ↦ (0,z.2)))

def monomial (z : Point) (i : ℕ × ℕ) := z.1^i.1 * z.2^i.2

def coeff (p : Series) (i : ℕ × ℕ) := ∑' s : index ⁻¹' {i}, expanded p (1,1) s

lemma expanded_monomial (p : Series) (z : Point) (s : Term) :
    expanded p z s = expanded p (1,1) s * monomial z (index s) := by
  classical
  let u (i : Fin s.1) := if i ∈ s.2 then z.1 else z.2
  have hu : (∏ i, u i) = monomial z (index s) := by
    have h₁ : Finset.univ.filter (fun i ↦ i ∈ s.2) = s.2 := by ext; simp
    have h₂ : Finset.univ.filter (fun i ↦ i ∉ s.2) = s.2ᶜ := by ext; simp
    unfold u
    rw [Finset.prod_ite,h₁,h₂,Finset.prod_const,Finset.prod_const]
    rfl
  let v := s.2.piecewise (fun _ ↦ ((1,0):Point)) (fun _ ↦ ((0,1):Point))
  have hv : s.2.piecewise (fun _ ↦ (z.1,(0:ℝ))) (fun _ ↦ ((0:ℝ),z.2)) =
      fun i ↦ u i • v i := by
    funext i
    by_cases h : i ∈ s.2 <;> simp [u,v,h]
  unfold expanded
  rw [hv,(p s.1).map_smul_univ,hu,smul_eq_mul,mul_comm]

lemma expanded_bound (p : Series) (z : Point) (s : Term) :
    ‖expanded p z s‖ ≤ ‖p s.1‖ * ‖z‖^s.1 := by
  let v := s.2.piecewise (fun _ ↦ (z.1,(0:ℝ))) (fun _ ↦ ((0:ℝ),z.2))
  have hv (i : Fin s.1) : ‖v i‖ ≤ ‖z‖ := by
    by_cases h : i ∈ s.2
    · simpa [v,h] using norm_fst_le z
    · simpa [v,h] using norm_snd_le z
  have hb : (∏ i, ‖v i‖) ≤ ∏ _ : Fin s.1, ‖z‖ :=
    Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hv i)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hb
  exact ((p s.1).le_opNorm v).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

lemma expanded_summable {p : Series} {z : Point} {r : ℝ≥0}
    (h : (r:ℝ≥0∞) < p.radius) (hz : 2*‖z‖ ≤ r) : Summable (expanded p z) := by
  have hb : Summable (fun s : Term ↦ ‖p s.1‖ * ‖z‖^s.1) := by
    rw [summable_sigma_of_nonneg (fun s ↦ by positivity)]
    refine ⟨fun _ ↦ (hasSum_fintype _).summable,?_⟩
    have he (n : ℕ) : (∑' _ : Finset (Fin n), ‖p n‖ * ‖z‖^n) = ‖p n‖ * (2*‖z‖)^n := by
      simp [tsum_fintype,Fintype.card_finset,mul_pow,mul_left_comm]
    change Summable (fun n ↦ ∑' _ : Finset (Fin n), ‖p n‖ * ‖z‖^n)
    simp_rw [he]
    exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz n)
        (norm_nonneg _)) (p.summable_norm_mul_pow h)
  exact hb.of_norm_bounded (expanded_bound p z)

lemma expanded_sum (p : Series) (z : Point) (n : ℕ) :
    HasSum (fun s : Finset (Fin n) ↦ expanded p z ⟨n,s⟩) (p n (fun _ ↦ z)) := by
  have hz : (fun _ : Fin n ↦ z) = (fun _ ↦ (z.1,0)) + (fun _ ↦ (0,z.2)) := by
    funext i; simp
  rw [hz,(p n).map_add_univ]
  exact hasSum_fintype _

lemma fiber_term (p : Series) (z : Point) (i : ℕ × ℕ) :
    (∑' s : index ⁻¹' {i}, expanded p z s) = coeff p i * monomial z i := by
  unfold coeff
  rw [←tsum_mul_right]
  apply tsum_congr
  intro s
  rw [expanded_monomial,show index s = i from s.property]

/-- An absolutely convergent Taylor series on a square of positive radius. -/
theorem analytic_series {f : Point → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ r > 0, ∃ c : ℕ × ℕ → ℝ, Summable (fun i ↦ |c i| * r^(i.1+i.2)) ∧
      ∀ z : Point, ‖z‖ ≤ r → HasSum (fun i ↦ c i * monomial z i) (f z) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq,hpr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.radius_pos
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  obtain ⟨s,hs,he⟩ := Metric.eventually_nhds_iff.mp hp.eventually_hasSum_sub
  let r := min s (q:ℝ) / 2
  have hr : 0 < r := by unfold r; positivity
  have hfr (z : Point) (hz : ‖z‖ ≤ r) :
      HasSum (fun i ↦ coeff p i * monomial z i) (f z) := by
    have hzr : 2*‖z‖ ≤ q := by unfold r at hz; linarith [min_le_right s (q:ℝ)]
    have hzs : dist z 0 < s := by
      rw [dist_zero_right]
      unfold r at hz
      linarith [min_le_left s (q:ℝ)]
    have hz' := he hzs
    rw [sub_zero] at hz'
    have hH := hz'.sigma_of_hasSum (expanded_sum p z) (expanded_summable hpr hzr)
    simpa only [fiber_term] using hH.tsum_fiberwise index
  refine ⟨r,hr,coeff p,?_,hfr⟩
  have ha := (hfr (r,r) (by simp [Prod.norm_def,Real.norm_of_nonneg hr.le])).summable.norm
  simpa only [monomial,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos hr,pow_add] using ha

end Dulac.Saddle.Taylor
