module

public import Dulac.Algebra.Projection
public import Dulac.Algebra.ProductCutoffs

@[expose] public section

/-!
# Independent weighted presentations and coordinate extraction

We work with summable majorants of the supremum norms in (4.9).
Any rectangular enlargement of the exponent grid is permitted.
The estimate for the extracted coefficient applies on the entire
projected summand domain. A strict decrease of the summation weight
absorbs the polynomial index cost (4.11)–(4.12).
-/

noncomputable section

open Filter Topology
open scoped NNReal

namespace Dulac.Algebra

open Recovery

variable {n : ℕ}

namespace Piece

variable {U : Set (CPoint n)} {B B' : Region n} {G : Grids n}

def rebase (p : Piece U B G) (he : B = B') : Piece U B' G where
  f := p.f
  analytic := p.analytic
  bound := p.bound
  norm_le := p.norm_le
  restriction := he ▸ p.restriction
  onCore := by subst B'; exact p.onCore

def scale (p : Piece U B G) (z : ℂ) : Piece U B G where
  f := fun x => z * p.f x
  analytic := fun hγ ht => analyticAt_const.mul (p.analytic hγ ht)
  bound := ‖z‖ * p.bound
  norm_le := by
    intro x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (p.norm_le x hx) (norm_nonneg z)
  restriction := z • p.restriction
  onCore := by intro T; rw [p.onCore, map_smul]; rfl

end Piece

/-- A weighted presentation with the domains and product cores of (4.5)–(4.6).
Analyticity is tested on complex analytic curves. -/
structure Family (A : Region n) (G : Grids n) (r : ℝ) where
  wide : Real.pi / 2 < A.θ
  grows : 1 < r
  term : (l : ℕ) → Piece (A.summand l) (A.deep l) G
  summable : Summable (fun l => r ^ l * (term l).bound)

namespace Family

variable {A : Region n} {G : Grids n} {r : ℝ} (p : Family A G r)

def value (T : CPoint n) : ℂ := ∑' l, (p.term l).f T

def cost : ℝ := ∑' l, r ^ l * (p.term l).bound

theorem bound_nonneg (l : ℕ) : 0 ≤ (p.term l).bound := by
  let x := ofR (fun i => (A.core i).L + 1)
  have h : x ∈ A.common := A.real_mem fun i => lt_add_one _
  exact (norm_nonneg _).trans ((p.term l).norm_le x (A.common_subset_summand l h))

theorem bound_le (l : ℕ) : (p.term l).bound ≤ r ^ l * (p.term l).bound :=
  le_mul_of_one_le_left (p.bound_nonneg _) (one_le_pow₀ p.grows.le)

theorem summable_bound : Summable (fun l => (p.term l).bound) :=
  Summable.of_nonneg_of_le p.bound_nonneg p.bound_le p.summable

theorem summable_norm {T : CPoint n} (hT : T ∈ A.common) :
    Summable (fun l => ‖(p.term l).f T‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun l => (p.term l).norm_le _ (A.common_subset_summand l hT)) p.summable_bound

theorem norm_value {T : CPoint n} (hT : T ∈ A.common) : ‖p.value T‖ ≤ p.cost :=
  (norm_tsum_le_tsum_norm (p.summable_norm hT)).trans
    ((p.summable_norm hT).tsum_le_tsum (fun l =>
      ((p.term l).norm_le T (A.common_subset_summand l hT)).trans (p.bound_le l)) p.summable)

theorem analytic : CurveAnalytic p.value A.common :=
  CurveAnalytic.tsum A.isOpen_common p.summable_bound
    (fun l _ _ hγ ht => (p.term l).analytic hγ (A.common_subset_summand l ht))
    (fun l x hx => (p.term l).norm_le x (A.common_subset_summand l hx))

def scale (z : ℂ) : Family A G r where
  wide := p.wide
  grows := p.grows
  term l := (p.term l).scale z
  summable := by
    simpa only [Piece.scale, mul_left_comm (r ^ _)] using p.summable.mul_left ‖z‖

theorem value_scale (z : ℂ) (T : CPoint n) : (p.scale z).value T = z * p.value T :=
  tsum_mul_left

variable {A : Region (n + 1)} {G : Grids (n + 1)} (p : Family A G r)

def part (a : ℝ) (l : ℕ) : CPoint n → ℂ :=
  (p.term l).coeff (A.extraction_domain l) a

def coeff (a : ℝ) (x : CPoint n) : ℂ := ∑' l, p.part a l x

theorem coeff_outside {a : ℝ} (ha : a ∉ (G (Fin.last n)).points) : p.coeff a = 0 := by
  funext x
  simp [coeff, part, Piece.coeff, Ser.coeff_outside ha]

/-- A single constant works for all presentations and all orders below the cutoff. -/
theorem part_bound (A : Region (n + 1)) (G : Grids (n + 1)) {b : ℝ} :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Family A G r) (a : ℝ), a < b → ∀ l x,
      x ∈ A.init.summand l →
      ‖p.part a l x‖ ≤ C * Real.exp (b * (A.deepCore l (Fin.last n)).L) * (p.term l).bound := by
  let i := Fin.last n
  obtain ⟨C, hc, hC⟩ := Ser.coeff_bound.{0} (b := b) (A.core i).pos (G i)
  refine ⟨C, hc, fun p a ha l x hx => ?_⟩
  let d := A.deepCore l i
  let f := (p.term l).slice (A.extraction_domain l) x
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha.le d.Lpos.le)
  exact (hC d le_rfl ℂ f a ha).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left he hc.le) ((p.term l).norm_slice _ hx) (norm_nonneg _) (by positivity))

theorem exists_extraction {r' : ℝ} (hr' : 1 < r') (hr : r' < r) {b : ℝ} (hb : 0 ≤ b) :
    ∃ K : ℝ, 0 < K ∧ ∀ a < b, ∃ q : Family A.init (Fin.init G) r',
      (∀ l, (q.term l).f = p.part a l) ∧ q.cost ≤ K * p.cost := by
  let i := Fin.last n
  have hp := zero_lt_one.trans hr'
  obtain ⟨C, hc, hC⟩ := part_bound (r := r) (b := b) A G
  obtain ⟨D, hd, hD⟩ := A.exp_cost i p.wide ((one_lt_div hp).mpr hr) hb
  let m := fun l => C * Real.exp (b * (A.deepCore l i).L) * (p.term l).bound
  have hm l : 0 ≤ m l :=
    mul_nonneg (mul_nonneg hc.le (Real.exp_nonneg _)) (p.bound_nonneg l)
  have hu l : r' ^ l * m l ≤ C * D * (r ^ l * (p.term l).bound) := by
    have he := hD l
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hp _)] at he
    have hf := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hc.le) (p.bound_nonneg l)
    unfold m
    linarith
  have hs := p.summable.mul_left (C * D)
  have hsu := Summable.of_nonneg_of_le (fun l => mul_nonneg (pow_nonneg hp.le _) (hm l)) hu hs
  refine ⟨C * D, mul_pos hc hd, fun a ha => ?_⟩
  let q : (l : ℕ) → Piece (A.init.summand l) (A.init.deep l) (Fin.init G) := fun l =>
    Piece.rebase
      { f := p.part a l
        analytic := (p.term l).analytic_coeff _ a
        bound := m l
        norm_le := hC p a ha l
        restriction := ProductSer.coeff (A.deep l) G a (p.term l).restriction
        onCore := (p.term l).coeff_onCore _ a }
      (A.deep_init l)
  refine ⟨⟨p.wide, hr', q, hsu⟩, fun _ => rfl, ?_⟩
  change ∑' l, r' ^ l * m l ≤ C * D * p.cost
  rw [cost, ← tsum_mul_left]
  exact hsu.tsum_le_tsum hu hs

theorem exists_coeff (a : ℝ) {r' : ℝ} (hr' : 1 < r') (hr : r' < r) :
    ∃ q : Family A.init (Fin.init G) r', (∀ l, (q.term l).f = p.part a l) ∧ q.value = p.coeff a := by
  obtain ⟨K, _, he⟩ := p.exists_extraction hr' hr (show 0 ≤ |a| + 1 by positivity)
  obtain ⟨q, hq, _⟩ := he a ((le_abs_self _).trans_lt (lt_add_one _))
  refine ⟨q, hq, funext fun x => ?_⟩
  simp only [value, hq, coeff]

theorem summable_part_norm (a : ℝ) {x : CPoint n} (hx : x ∈ A.init.common) :
    Summable (fun l => ‖p.part a l x‖) := by
  obtain ⟨r', h₁, h₂⟩ := exists_between p.grows
  obtain ⟨q, hq, _⟩ := p.exists_coeff a h₁ h₂
  simpa only [hq] using q.summable_norm hx

theorem analytic_coeff (a : ℝ) : CurveAnalytic (p.coeff a) A.init.common := by
  obtain ⟨r', h₁, h₂⟩ := exists_between p.grows
  obtain ⟨q, _, hq⟩ := p.exists_coeff a h₁ h₂
  rw [← hq]
  exact q.analytic

end Family
end Dulac.Algebra
