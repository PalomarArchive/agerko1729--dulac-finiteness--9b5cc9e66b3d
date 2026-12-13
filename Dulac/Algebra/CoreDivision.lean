module

public import Dulac.Algebra.Terms

@[expose] public section

/-!
# Dividing a tail on the entire product of smaller cores

No convergence of the formal expansion is assumed. The scalar
strict-gap estimate bounds the polynomial division map uniformly
on the entire product of cores. Density then gives a bounded
operator into the new polynomial closure.
-/

noncomputable section

open scoped NNReal BoundedContinuousFunction

namespace Dulac.Algebra.ProductSer

open Recovery

variable {n : ℕ} {A B : Region (n + 1)} {G H : Grids (n + 1)}

/-- Subtract the division order in the last coordinate. The use of
truncated subtraction is immaterial above the cutoff. -/
def lower (α : Exponent (n + 1)) (r : ℝ≥0) : Exponent (n + 1) :=
  Fin.snoc (Fin.init α) (α (Fin.last n) - r)

def raise (α : Exponent (n + 1)) (r : ℝ≥0) : Exponent (n + 1) :=
  Fin.snoc (Fin.init α) (α (Fin.last n) + r)

theorem lower_raise (α : Exponent (n + 1)) (r : ℝ≥0) : lower (raise α r) r = α := by
  simp [lower, raise]

theorem raise_lower (α : Exponent (n + 1)) {r : ℝ≥0} (hr : r ≤ α (Fin.last n)) :
    raise (lower α r) r = α := by
  simp [lower, raise, tsub_add_cancel_of_le hr]

theorem liftPower_lower (α : Exponent (n + 1)) (r : ℝ≥0) (hr : r ≤ α (Fin.last n))
    (T : CPoint (n + 1)) :
    liftPower (lower α r) T = power (-(r : ℝ)) (T (Fin.last n)) * liftPower α T := by
  rw [liftPower_init, liftPower_init, lower, Fin.init_snoc, Fin.snoc_last, NNReal.coe_sub hr,
    sub_eq_add_neg, add_comm, power_add, mul_assoc]

def ShiftGrid (G H : Grids (n + 1)) (r : ℝ≥0) : Prop :=
  ∀ α : Index G, r ≤ α.val (Fin.last n) → ∀ i, (lower α.val r i : ℝ) ∈ (H i).points

/-- Scalar point-evaluation of the divided tail, linear in the original function. -/
def tailEval (A : Region (n + 1)) (G : Grids (n + 1)) (T : A.base) (b : ℝ) (r : ℝ≥0) :
    ProductSer A G →L[ℂ] ℂ :=
  power (-(r : ℝ)) (T.val (Fin.last n)) •
    ((evalCurry A G T).comp ((Ser.tail _ _ _ b).comp (curry A G)))

theorem tailEval_apply (T : A.base) (b : ℝ) (r : ℝ≥0) (f : ProductSer A G) :
    tailEval A G T b r f = power (-(r : ℝ)) (T.val (Fin.last n)) * (point A G T f - cutEval T b f) := by
  simp only [tailEval, smul_apply, ContinuousLinearMap.comp_apply, eval_tail, smul_eq_mul]

theorem cutEval_term (T : A.base) (b : ℝ) (α : Index G) (z : ℂ) :
    cutEval T b (term A α z) =
      if (α.val (Fin.last n) : ℝ) < b then point A G T (term A α z) else 0 := by
  let a := (α.val (Fin.last n) : ℝ)
  unfold cutEval
  by_cases he : a < b
  · have ha : a ∈ (G (Fin.last n)).low b := Grid.mem_low.mpr ⟨α.property _, he⟩
    rw [ite_eq_left he, Finset.sum_eq_single a (fun x _ h => by
      rw [coeff_term, ite_eq_right h, map_zero, mul_zero]) (fun h => (h ha).elim)]
    rw [coeff_term, ite_eq_left rfl, point_term, point_term, liftPower_init]
    change _ * (z * liftPower (Fin.init α.val) (Fin.init T.val)) = _
    ring
  · rw [ite_eq_right he]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hne : x ≠ a := fun h => he (h ▸ (Grid.mem_low.mp hx).2)
    rw [coeff_term, ite_eq_right hne, map_zero, mul_zero]

variable {b : ℝ} {r : ℝ≥0} (hg : ShiftGrid G H r) (hA : B.base ⊆ A.base)
  (gap : Gap (A.core (Fin.last n)) (B.core (Fin.last n)) b (r : ℝ))

def shiftTerm (α : Index G) : ProductSer B H :=
  if h : b ≤ (α.val (Fin.last n) : ℝ) then
    term B ⟨lower α.val r, hg α (gap.lt.le.trans h)⟩ 1 else 0

def shiftPoly : (Index G →₀ ℂ) →ₗ[ℂ] ProductSer B H :=
  Finsupp.linearCombination ℂ (shiftTerm hg gap)

theorem point_shiftPoly (T : B.base) (p : Index G →₀ ℂ) :
    point B H T (shiftPoly hg gap p) =
      tailEval A G ⟨T.val, hA T.property⟩ b r (fromPoly A G p) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single α z =>
    rw [shiftPoly, Finsupp.linearCombination_single, map_smul, tailEval_apply]
    change z * point B H T (shiftTerm hg gap α) = _ *
      (point A G _ (term A α z) - cutEval _ _ (term A α z))
    rw [cutEval_term, shiftTerm]
    split
    next he =>
      have hr : r ≤ α.val (Fin.last n) := gap.lt.le.trans he
      rw [ite_eq_right he.not_gt, sub_zero, point_term, point_term, one_mul, liftPower_lower _ _ hr]
      ring
    next he =>
      rw [ite_eq_left (lt_of_not_ge he), sub_self, map_zero, mul_zero, mul_zero]

include hA in
private theorem shiftPoly_bound :
    ∃ K, ∀ p, ‖shiftPoly hg gap p‖ ≤ K * ‖fromPoly A G p‖ := by
  let L := (Ser.tail (G (Fin.last n)) (A.core (Fin.last n)) _ b).comp (curry A G)
  let C := Gap.factor (A.core (Fin.last n)) (B.core (Fin.last n)) b r
  have hc : 0 ≤ C := Real.exp_nonneg _
  refine ⟨C * ‖L‖, fun p => ?_⟩
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro T
  change ‖point B H T (shiftPoly hg gap p)‖ ≤ _
  rw [point_shiftPoly hg hA gap, tailEval, smul_apply, ContinuousLinearMap.comp_apply,
    evalCurry, ContinuousLinearMap.comp_apply, ← map_smul]
  refine (norm_point _ _ _ _).trans ?_
  have h := Ser.norm_divided_tail gap (last B T) (curry A G (fromPoly A G p))
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (L.le_opNorm (fromPoly A G p)) hc)

/-- Extension of polynomial division to the uniform closure. -/
def divideTail : ProductSer A G →L[ℂ] ProductSer B H :=
  (shiftPoly hg gap).extendOfNorm (fromPoly A G)

include hA in
theorem divideTail_poly (p : Index G →₀ ℂ) :
    divideTail hg gap (fromPoly A G p) = shiftPoly hg gap p :=
  LinearMap.extendOfNorm_eq (dense A G) (shiftPoly_bound hg hA gap) p

theorem point_divideTail (T : B.base) (f : ProductSer A G) :
    point B H T (divideTail hg gap f) = tailEval A G ⟨T.val, hA T.property⟩ b r f := by
  refine (dense A G).induction_on f (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro p
  rw [divideTail_poly hg hA gap, point_shiftPoly hg hA gap]

end Dulac.Algebra.ProductSer
