module

public import Dulac.Algebra.DivisionRegion

@[expose] public section

/-!
# Bounded divided remainders as weighted presentations

The estimate is on the full restricted summand domains. Projected
coefficient functions are reinserted there using face weights.
-/

noncomputable section

open Filter Topology
open scoped NNReal

namespace Dulac.Algebra

open Recovery

variable {n : ℕ}

theorem analyticAt_init {f : ℂ → CPoint (n + 1)} {t : ℂ} (hf : AnalyticAt ℂ f t) :
    AnalyticAt ℂ (fun z => Fin.init (f z)) t :=
  analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp hf i.castSucc

theorem analyticAt_power {f : ℂ → ℂ} {t : ℂ} (hf : AnalyticAt ℂ f t) (a : ℝ) :
    AnalyticAt ℂ (fun z => power a (f z)) t :=
  (analyticAt_const.mul hf).cexp

namespace Family

variable {A : Region (n + 1)} {G H : Grids (n + 1)} {s s' : ℝ}
  (p : Family A G s) {b : ℝ} {r : ℝ≥0} (h : (r : ℝ) < b)

def dividedTerm (b : ℝ) (r : ℝ≥0) (l : ℕ) (T : CPoint (n + 1)) :=
  power (-(r : ℝ)) (T (Fin.last n)) * p.errorTerm b l T

theorem analytic_dividedTerm (l : ℕ) :
    CurveAnalytic (p.dividedTerm b r l) ((A.division h).summand l) := by
  intro γ t hγ ht
  have hd := (A.division_refines h).summand_subset l ht
  have hp := A.division_init_summand h ht
  have ha := analyticAt_pi_iff.mp hγ (Fin.last n)
  refine (analyticAt_power ha _).mul (((p.term l).analytic hγ hd).sub ?_)
  refine Finset.analyticAt_fun_sum _ fun a _ => ?_
  exact (analyticAt_power ha _).mul <|
    (p.term l).analytic_coeff (A.extraction_domain l) a (analyticAt_init hγ) hp

theorem dividedTerm_onCore (l : ℕ) (T : (A.deep l).base) :
    p.dividedTerm b r l T.val =
      ProductSer.tailEval (A.deep l) G T b r (p.term l).restriction := by
  rw [ProductSer.tailEval_apply, dividedTerm, errorTerm, (p.term l).onCore]
  congr 2
  refine Finset.sum_congr rfl fun a _ => ?_
  exact congrArg _ ((p.term l).coeff_onCore (A.extraction_domain l) a (ProductSer.head _ T))

include p in
theorem dividedTerm_bound {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (p : Family A G s) l T, T ∈ (A.division h).summand l →
      ‖p.dividedTerm b r l T‖ ≤ K * (ρ ^ l * (p.term l).bound) := by
  obtain ⟨K, hk, hK⟩ := p.errorTerm_bound (A.div_gap h) hρ
  refine ⟨K, hk, fun p l T hT => ?_⟩
  have he := hK p l T ((A.division_refines h).summand_subset l hT)
    (A.division_init_summand h hT) (hT.1 _)
  rw [dividedTerm, norm_mul, norm_power, neg_neg]
  refine (mul_le_mul_of_nonneg_left he (Real.exp_nonneg _)).trans_eq ?_
  rw [neg_mul, Real.exp_neg]
  field_simp

/-- A whole-domain divided remainder, including the weighted estimate.
The same constant applies to all presentations with these data. -/
theorem exists_dividedTail (hG : ProductSer.ShiftGrid G H r) (hs' : 1 < s') (hs : s' < s) :
    ∃ q : Family (A.division h) H s',
      (∀ l, (q.term l).f = p.dividedTerm b r l) ∧
      ∀ T ∈ (A.division h).common,
        q.value T = power (-(r : ℝ)) (T (Fin.last n)) * (p.value T - p.cutEval b T) := by
  have hs₀ := zero_lt_one.trans hs'
  obtain ⟨K, hk, hK⟩ := p.dividedTerm_bound h ((one_lt_div hs₀).mpr hs)
  let B := A.division h
  let m := fun l => K * ((s / s') ^ l * (p.term l).bound)
  have hsum : Summable (fun l => s' ^ l * m l) := by
    have he l : s' ^ l * m l = K * (s ^ l * (p.term l).bound) := by
      unfold m
      rw [div_pow]
      field_simp
    simp only [he]
    exact p.summable.mul_left K
  have he l : (B.deep l).base ⊆ (A.deep l).base := (A.division_refines h).productCore_subset l
  let piece : (l : ℕ) → Piece (B.summand l) (B.deep l) H := fun l =>
    { f := p.dividedTerm b r l
      analytic := p.analytic_dividedTerm h l
      bound := m l
      norm_le := hK p l
      restriction := ProductSer.divideTail hG (A.deep_gap h l) (p.term l).restriction
      onCore := fun T =>
        (p.dividedTerm_onCore l ⟨T.val, he l T.property⟩).trans
          (ProductSer.point_divideTail hG (he l) (A.deep_gap h l) T _).symm }
  refine ⟨⟨p.wide, hs', piece, hsum⟩, fun _ => rfl, fun T hT => ?_⟩
  exact ((p.hasSum_errorTerm b ((A.division_refines h).common_subset hT)).mul_left _).tsum_eq

end Family
end Dulac.Algebra
