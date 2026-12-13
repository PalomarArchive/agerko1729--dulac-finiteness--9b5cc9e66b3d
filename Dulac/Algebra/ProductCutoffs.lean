module

public import Dulac.Algebra.ProductSeries

@[expose] public section

/-!
# Orthant cutoffs for the product-core closure

Direction phases remain complex. A fixed positive gap in the last coordinate
gives a power-saving estimate, uniformly in the remaining variables.
-/

noncomputable section

open Filter Topology
open scoped NNReal

namespace Dulac.Algebra

open Recovery

variable {n : ℕ}

/-- Converting a centred coefficient into an unrotated coefficient. -/
def phase (a d : ℝ) : ℂ := power a (d * Complex.I)

theorem phase_ne_zero (a d : ℝ) : phase a d ≠ 0 := Complex.exp_ne_zero _

theorem power_coords (d x : Point n) (i : Fin n) (a : ℝ) (hx : 0 < x i) :
    power a (Region.coords d x i) = ((x i ^ a : ℝ) : ℂ) * phase a (d i) := by
  have he := Complex.re_add_im (Region.coords d x i)
  change ((-Real.log (x i) : ℝ) : ℂ) + (d i : ℂ) * Complex.I = Region.coords d x i at he
  rw [← he, power, mul_add, Complex.exp_add, Real.rpow_def_of_pos hx,
    Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, neg_mul_neg, mul_comm (a : ℂ)]
  rfl

namespace ProductSer

variable {A : Region n} {G : Grids n}

/-- Extend by zero away from the domain. This does not change the germ of
the restriction. -/
def values (d : Point n) (f : ProductSer A G) (x : Point n) : ℂ := by
  classical
  exact if h : Region.coords d x ∈ A.base then point A G ⟨_, h⟩ f else 0

theorem values_of_mem (d x : Point n) (f : ProductSer A G) (h : Region.coords d x ∈ A.base) :
    values d f x = point A G ⟨_, h⟩ f := by
  simp [values, h]

@[simp] theorem values_zero (d : Point n) : values d (0 : ProductSer A G) = 0 := by
  funext x
  simp [values]

variable (A : Region (n + 1)) (G : Grids (n + 1))

def dirCoeff (d : Point (n + 1)) (a : ℝ≥0) :
    ProductSer A G →L[ℂ] ProductSer A.init (Fin.init G) :=
  phase a (d (Fin.last n)) • coeff A G a

variable {A G}

theorem dirCoeff_outside (d : Point (n + 1)) {a : ℝ≥0}
    (ha : (a : ℝ) ∉ (G (Fin.last n)).points) (f : ProductSer A G) :
    dirCoeff A G d a f = 0 := by
  simp [dirCoeff, coeff_outside A G ha]

def coeffValues (d : Point (n + 1)) (f : ProductSer A G) : Coeff n :=
  fun a => values (Fin.init d) (dirCoeff A G d a f)

theorem coeffValues_outside (d : Point (n + 1)) {a : ℝ≥0}
    (ha : (a : ℝ) ∉ (G (Fin.last n)).points) (f : ProductSer A G) :
    coeffValues d f a = 0 := by
  simp [coeffValues, dirCoeff_outside d ha]

def cutEval (T : A.base) (v : ℝ) (f : ProductSer A G) :=
  ∑ a ∈ (G (Fin.last n)).low v,
    power a (T.val (Fin.last n)) * point _ _ (head A T) (coeff A G a f)

theorem eval_tail (T : A.base) (v : ℝ) (f : ProductSer A G) :
    evalCurry A G T (Ser.tail _ _ _ v (curry A G f)) =
      point A G T f - cutEval T v f := by
  rw [Ser.tail_apply, map_sub, eval_curry, evalCurry, ContinuousLinearMap.comp_apply,
    Ser.point_fromPoly, Ser.eval_cut, map_sum]
  simp only [map_smul, smul_eq_mul, cutEval, last, coeff, ContinuousLinearMap.comp_apply]

set_option maxHeartbeats 1200000 in
/-- Core estimate for the tail after a last-coordinate cutoff. -/
theorem tail_bound {v r : ℝ} {p : Core} (gap : Gap (A.core (Fin.last n)) p v r)
    (f : ProductSer A G) :
    ∃ C : ℝ, ∀ T : A.base, T.val (Fin.last n) ∈ p.domain →
      ‖point A G T f - cutEval T v f‖ ≤ C * Real.exp (-r * (T.val (Fin.last n)).re) := by
  let g := curry A G f
  let t := Ser.tail (G (Fin.last n)) (A.core (Fin.last n)) _ v g
  let C := Gap.factor (A.core (Fin.last n)) p v r * ‖t‖
  refine ⟨C, fun T hT => ?_⟩
  rw [← eval_tail, evalCurry, ContinuousLinearMap.comp_apply]
  refine (norm_point A.init (Fin.init G) (head A T) _).trans ?_
  have he := Ser.norm_divided_tail gap ⟨T.val (Fin.last n), hT⟩ g
  rw [norm_smul, norm_power, neg_neg] at he
  rw [neg_mul, Real.exp_neg, le_mul_inv_iff₀ (Real.exp_pos _), mul_comm]
  exact he

/-- Translate between a real-exponent grid and nonnegative cutoffs. -/
def lowNN (g : Grid) (v : ℝ) : Finset ℝ≥0 :=
  (g.low v).image Real.toNNReal

theorem mem_lowNN {g : Grid} {v : ℝ} {a : ℝ≥0} :
    a ∈ lowNN g v ↔ (a : ℝ) ∈ g.points ∧ (a : ℝ) < v := by
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    have hr := Grid.mem_low.mp hx
    rwa [Real.coe_toNNReal _ (g.nonneg x hr.1)]
  · intro h
    exact Finset.mem_image.mpr ⟨a, Grid.mem_low.mpr h, by simp⟩

theorem cutEval_trunc (d x : Point (n + 1)) (f : ProductSer A G) (v : ℝ)
    (hx : 0 < x (Fin.last n)) (ht : Region.coords d x ∈ A.base) :
    cutEval ⟨Region.coords d x, ht⟩ v f =
      trunc (coeffValues d f) (lowNN (G (Fin.last n)) v) x := by
  let g := G (Fin.last n)
  have hp (a : ℝ) (ha : a ∈ g.low v) : (a.toNNReal : ℝ) = a :=
    Real.coe_toNNReal a (g.nonneg _ (Grid.mem_low.mp ha).1)
  have hi : Set.InjOn Real.toNNReal (g.low v) := by
    intro a ha b hb he
    rw [← hp a ha, ← hp b hb, he]
  have hhead : Region.coords (Fin.init d) (Fin.init x) ∈ A.init.base := fun i => ht i.castSucc
  rw [trunc, lowNN, Finset.sum_image hi, cutEval]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [coeffValues, values_of_mem _ _ _ hhead, dirCoeff, smul_apply, map_smul,
    smul_eq_mul, hp a ha, power_coords d x (Fin.last n) a hx, mul_assoc]
  rfl

theorem cutEval_trunc_insert (d x : Point (n + 1)) (f : ProductSer A G) {v : ℝ} {b : ℝ≥0}
    (hb : (b : ℝ) < v) (hx : 0 < x (Fin.last n)) (ht : Region.coords d x ∈ A.base) :
    cutEval ⟨Region.coords d x, ht⟩ v f =
      trunc (coeffValues d f) (insert b (lowNN (G (Fin.last n)) v)) x := by
  rw [cutEval_trunc d x f v hx ht]
  by_cases he : b ∈ lowNN (G (Fin.last n)) v
  · rw [Finset.insert_eq_of_mem he]
  · have ho : (b : ℝ) ∉ (G (Fin.last n)).points := fun h => he (mem_lowNN.mpr ⟨h, hb⟩)
    simp only [trunc, Finset.sum_insert he, coeffValues_outside d ho, Pi.zero_apply,
      mul_zero, zero_add]

/-- C3 on the orthant for the pure-power closure, with no additional hypotheses. -/
theorem cutoffs (d : Point (n + 1)) (f : ProductSer A G) :
    Cutoffs (values d f) (coeffValues d f) := by
  intro b
  let g := G (Fin.last n)
  obtain ⟨v, hv, hgap⟩ := g.exists_gap b
  obtain ⟨r, hbr, hrv⟩ := exists_between hv
  obtain ⟨p, hp⟩ := Gap.exists_core (A.core (Fin.last n)) (b.property.trans hbr.le) hrv
  obtain ⟨C, hC⟩ := tail_bound hp f
  refine ⟨insert b (lowNN g v), Finset.mem_insert_self .., ?_, ?_, r - b, sub_pos.mpr hbr, C, ?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact le_rfl
    · obtain ⟨ha, hav⟩ := mem_lowNN.mp ha
      exact le_of_not_gt fun h => hav.not_ge (hgap _ ha h)
  · intro a ha hn
    have ho : (a : ℝ) ∉ g.points :=
      fun h => hn (Finset.mem_insert_of_mem
        (mem_lowNN.mpr ⟨h, (NNReal.coe_le_coe.mpr ha).trans_lt hv⟩))
    rw [coeffValues_outside d ho f]
  · let B : Region (n + 1) := { A with core := fun _ => p }
    filter_upwards [eventually_pos _, A.eventually_base d, B.eventually_base d] with x hx ha hb
    rw [values_of_mem _ _ _ ha, ← cutEval_trunc_insert d x f hv (hx _) ha]
    have he := hC ⟨_, ha⟩ (hb (Fin.last n))
    rw [show (b : ℝ) + (r - b) = r by ring, Real.rpow_def_of_pos (hx _)]
    simpa only [Region.coords, neg_mul_neg, mul_comm r] using he

end ProductSer
end Dulac.Algebra
