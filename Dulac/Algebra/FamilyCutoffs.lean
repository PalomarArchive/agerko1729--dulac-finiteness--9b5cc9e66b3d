module

public import Dulac.Algebra.Family

@[expose] public section

/-!
# Cutoffs of weighted sums

Uniform on the common domain with the last winding core narrowed, and
on the positive orthant in any admissible direction. The first estimate
applies to each summand on the part of its domain that projects into
the domain of its coefficients.
-/

noncomputable section

open Filter Topology
open scoped NNReal

namespace Dulac.Algebra.Family

open Recovery

variable {n : ℕ} {A : Region (n + 1)} {G : Grids (n + 1)} {r : ℝ} (p : Family A G r)

def errorTerm (b : ℝ) (l : ℕ) (T : CPoint (n + 1)) :=
  (p.term l).f T - ∑ a ∈ (G (Fin.last n)).low b, power a (T (Fin.last n)) * p.part a l (Fin.init T)

def cutEval (b : ℝ) (T : CPoint (n + 1)) :=
  ∑ a ∈ (G (Fin.last n)).low b, power a (T (Fin.last n)) * p.coeff a (Fin.init T)

include p in
theorem errorTerm_bound {b t : ℝ} {e : Core} (gap : Gap (A.core (Fin.last n)) e b t)
    {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (p : Family A G r) l T, T ∈ A.summand l →
      Fin.init T ∈ A.init.summand l → T (Fin.last n) ∈ e.domain →
      ‖p.errorTerm b l T‖ ≤ K * Real.exp (-t * (T (Fin.last n)).re) * (ρ ^ l * (p.term l).bound) := by
  let i := Fin.last n
  obtain ⟨C, hc, hC⟩ := uniform_tail (G i) gap
  obtain ⟨D, hd, hD⟩ := A.exp_cost i p.wide hρ gap.bpos.le
  refine ⟨C * D, mul_nonneg hc hd.le, fun p l T hT hx hy => ?_⟩
  let d := A.deepCore l i
  let f : Ser (G i) d ℂ := (p.term l).slice (A.extraction_domain l) (Fin.init T)
  have hL : (A.core i).L ≤ d.L := le_add_of_nonneg_right
    (mul_nonneg (A.coreOrder i).property (Region.logIndex_nonneg l))
  have he : ∀ h : T i ∈ d.domain, (p.term l).f T = Ser.point (G i) d ℂ ⟨_, h⟩ f := by
    intro h
    have hm := (p.term l).point_slice (A.extraction_domain l) hx ⟨T (Fin.last n), h⟩
    rw [Fin.snoc_init_self] at hm
    exact hm.symm
  have hb := hC d rfl hL f (p.term l).bound _ hy ((p.term l).f T)
    ((p.term l).norm_slice _ hx) ((p.term l).norm_le _ hT) he
  rw [Ser.eval_cut] at hb
  calc
    _ ≤ C * Real.exp (b * d.L) * Real.exp (-t * (T i).re) * (p.term l).bound := hb
    _ ≤ C * (D * ρ ^ l) * Real.exp (-t * (T i).re) * (p.term l).bound :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hD l) hc) (Real.exp_nonneg _)) (p.bound_nonneg l)
    _ = _ := by ring

theorem hasSum_errorTerm (b : ℝ) {T : CPoint (n + 1)} (hT : T ∈ A.common) :
    HasSum (fun l => p.errorTerm b l T) (p.value T - p.cutEval b T) := by
  refine (p.summable_norm hT).of_norm.hasSum.sub (hasSum_sum fun a _ => ?_)
  exact (p.summable_part_norm a (Region.common_init hT)).of_norm.hasSum.mul_left _

include p in
theorem error_bound {b t : ℝ} {e : Core} (gap : Gap (A.core (Fin.last n)) e b t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (p : Family A G r) T, T ∈ A.common → T (Fin.last n) ∈ e.domain →
      ‖p.value T - p.cutEval b T‖ ≤ K * Real.exp (-t * (T (Fin.last n)).re) * p.cost := by
  obtain ⟨K, hk, hK⟩ := p.errorTerm_bound gap p.grows
  refine ⟨K, hk, fun p T hT he => ?_⟩
  have hu l := hK p l T (A.common_subset_summand l hT)
    (A.init.common_subset_summand l (Region.common_init hT)) he
  have hs := p.summable.mul_left (K * Real.exp (-t * (T (Fin.last n)).re))
  have hm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hu hs
  rw [← (p.hasSum_errorTerm b hT).tsum_eq, cost, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hm).trans (hm.tsum_le_tsum hu hs)

def dirCoeff (d : Point (n + 1)) (a : ℝ≥0) (z : CPoint n) : ℂ :=
  phase a (d (Fin.last n)) * p.coeff a z

def coeffValues (d : Point (n + 1)) : Coeff n :=
  fun a => Region.values (Fin.init d) (p.dirCoeff d a)

theorem coeffValues_outside (d : Point (n + 1)) {a : ℝ≥0}
    (ha : (a : ℝ) ∉ (G (Fin.last n)).points) : p.coeffValues d a = 0 := by
  funext x
  simp [coeffValues, Region.values, dirCoeff, coeff_outside p ha]

theorem exists_dirCoeff (d : Point (n + 1)) (a : ℝ≥0) {r' : ℝ} (hr' : 1 < r') (hr : r' < r) :
    ∃ q : Family A.init (Fin.init G) r', q.value = p.dirCoeff d a := by
  obtain ⟨q, _, hq⟩ := p.exists_coeff a hr' hr
  refine ⟨q.scale (phase a (d (Fin.last n))), funext fun x => ?_⟩
  rw [value_scale, hq]
  rfl

theorem analytic_dirCoeff (d : Point (n + 1)) (a : ℝ≥0) :
    CurveAnalytic (p.dirCoeff d a) A.init.common :=
  fun hγ ht => analyticAt_const.mul (p.analytic_coeff a hγ ht)

theorem cutEval_trunc (d x : Point (n + 1)) (v : ℝ) (hx : 0 < x (Fin.last n)) :
    p.cutEval v (Region.coords d x) =
      trunc (p.coeffValues d) (ProductSer.lowNN (G (Fin.last n)) v) x := by
  let g := G (Fin.last n)
  have hp (a : ℝ) (ha : a ∈ g.low v) : (a.toNNReal : ℝ) = a :=
    Real.coe_toNNReal a (g.nonneg _ (Grid.mem_low.mp ha).1)
  have hi : Set.InjOn Real.toNNReal (g.low v) := by
    intro a ha b hb he
    rw [← hp a ha, ← hp b hb, he]
  rw [trunc, ProductSer.lowNN, Finset.sum_image hi, cutEval]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [coeffValues, Region.values, dirCoeff, hp a ha, power_coords d x (Fin.last n) a hx,
    mul_assoc]
  rfl

theorem cutEval_trunc_insert (d x : Point (n + 1)) {v : ℝ} {b : ℝ≥0}
    (hb : (b : ℝ) < v) (hx : 0 < x (Fin.last n)) :
    p.cutEval v (Region.coords d x) =
      trunc (p.coeffValues d) (insert b (ProductSer.lowNN (G (Fin.last n)) v)) x := by
  rw [p.cutEval_trunc d x v hx]
  by_cases he : b ∈ ProductSer.lowNN (G (Fin.last n)) v
  · rw [Finset.insert_eq_of_mem he]
  · have ho : (b : ℝ) ∉ (G (Fin.last n)).points :=
      fun h => he (ProductSer.mem_lowNN.mpr ⟨h, hb⟩)
    simp only [trunc, Finset.sum_insert he, p.coeffValues_outside d ho, Pi.zero_apply,
      mul_zero, zero_add]

/-- C3 orthant bounds for *all* weighted presentations. -/
theorem cutoffs {d : Point (n + 1)} (hd : A.admissible d) :
    Cutoffs (Region.values d p.value) (p.coeffValues d) := by
  intro b
  let g := G (Fin.last n)
  obtain ⟨v, hv, hgap⟩ := g.exists_gap b
  obtain ⟨t, hbt, htv⟩ := exists_between hv
  obtain ⟨e, he⟩ := Gap.exists_core (A.core (Fin.last n)) (b.property.trans hbt.le) htv
  obtain ⟨K, _, hK⟩ := p.error_bound he
  refine ⟨insert b (ProductSer.lowNN g v), Finset.mem_insert_self .., ?_, ?_, t - b,
    sub_pos.mpr hbt, K * p.cost, ?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact le_rfl
    · obtain ⟨ha, hav⟩ := ProductSer.mem_lowNN.mp ha
      exact le_of_not_gt fun h => hav.not_ge (hgap _ ha h)
  · intro a ha hn
    have ho : (a : ℝ) ∉ g.points :=
      fun h => hn (Finset.mem_insert_of_mem
        (ProductSer.mem_lowNN.mpr ⟨h, (NNReal.coe_le_coe.mpr ha).trans_lt hv⟩))
    rw [p.coeffValues_outside d ho]
  · let B : Region (n + 1) := { A with core := fun _ => e }
    filter_upwards [eventually_pos _, A.eventually_common hd, B.eventually_base d] with x hx ha hb
    rw [Region.values, ← p.cutEval_trunc_insert d x hv (hx _)]
    have hu := hK p _ ha (hb (Fin.last n))
    rw [show (b : ℝ) + (t - b) = t by ring, Real.rpow_def_of_pos (hx _)]
    simpa only [Region.coords, neg_mul_neg, mul_comm t, mul_right_comm K] using hu

end Dulac.Algebra.Family
