module

public import Dulac.Algebra.Slices
public import Dulac.Recovery.ExactDivision

@[expose] public section

/-!
# The pure-power closure on a product of winding cores

We allow a product of locally finite coordinate grids. This contains in
particular the closure for a non-rectangular grid with those projections.
The crucial currying map takes values in the *Banach space* of functions
on the remaining product, so scalar recovery gives uniform estimates.
-/

noncomputable section

open scoped NNReal BoundedContinuousFunction

namespace Dulac.Algebra

open Recovery

variable {n : ℕ} (A : Region n)

abbrev Grids (n : ℕ) := Fin n → Grid
abbrev Index (G : Grids n) := {α : Exponent n // ∀ i, (α i : ℝ) ∈ (G i).points}

/-- In centred coordinates the coefficient phases are absorbed into the coefficients. -/
def liftPower (α : Exponent n) (T : CPoint n) : ℂ :=
  ∏ i, power (α i) (T i)

theorem liftPower_norm_le (α : Exponent n) {T : CPoint n} (hT : T ∈ A.base) :
    ‖liftPower α T‖ ≤ 1 := by
  rw [liftPower, norm_prod]
  refine Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => ?_)
  rw [norm_power, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (α i).property)
    ((A.core i).Lpos.trans (hT i).1).le

theorem liftPower_init (α : Exponent (n + 1)) (T : CPoint (n + 1)) :
    liftPower α T = power (α (Fin.last n)) (T (Fin.last n)) *
      liftPower (Fin.init α) (Fin.init T) := by
  rw [liftPower, Fin.prod_univ_castSucc, mul_comm]
  rfl

def boundedPower (α : Exponent n) : A.base →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun T => liftPower α T.val)
    (continuous_finsetProd _ fun i _ => Complex.continuous_exp.comp <|
      continuous_const.mul ((continuous_apply i).comp continuous_subtype_val))
    1 fun T => liftPower_norm_le A α T.property

variable (G : Grids n)

def realize : (Index G →₀ ℂ) →ₗ[ℂ] (A.base →ᵇ ℂ) :=
  Finsupp.linearCombination ℂ (fun α => boundedPower A α.val)

/-- Closure in the supremum norm on the *whole* product of cores. -/
def ProductSer : Submodule ℂ (A.base →ᵇ ℂ) := (realize A G).range.topologicalClosure

namespace ProductSer

instance : CompleteSpace (ProductSer A G) := by
  have : IsClosed ((ProductSer A G) : Set (A.base →ᵇ ℂ)) := isClosed_closure
  infer_instance

def fromPoly : (Index G →₀ ℂ) →ₗ[ℂ] ProductSer A G :=
  (realize A G).codRestrict _ fun p =>
    (realize A G).range.le_topologicalClosure ⟨p, rfl⟩

theorem dense : DenseRange (fromPoly A G) := by
  intro f
  rw [closure_subtype]
  exact closure_mono (by rintro _ ⟨p, rfl⟩; exact ⟨_, ⟨p, rfl⟩, rfl⟩)
    (show f.val ∈ closure (Set.range (realize A G)) from f.property)

def point (T : A.base) : ProductSer A G →L[ℂ] ℂ :=
  (BoundedContinuousFunction.evalCLM ℂ T).comp (ProductSer A G).subtypeL

theorem norm_point (T : A.base) (f : ProductSer A G) : ‖point A G T f‖ ≤ ‖f‖ :=
  f.val.norm_coe_le_norm T

@[simp] theorem point_single (T : A.base) (α : Index G) (x : ℂ) :
    point A G T (fromPoly A G (Finsupp.single α x)) = x * liftPower α.val T.val := by
  change realize A G (Finsupp.single α x) T = _
  rw [realize, Finsupp.linearCombination_single]
  rfl

variable {A G}

theorem point_ext {f g : ProductSer A G} (h : ∀ T, point A G T f = point A G T g) : f = g := by
  ext T
  exact h T

variable (A : Region (n + 1)) (G : Grids (n + 1))

abbrev Curried := Ser (G (Fin.last n)) (A.core (Fin.last n)) (ProductSer A.init (Fin.init G))

def head (T : A.base) : A.init.base :=
  ⟨Fin.init T.val, fun i => T.property i.castSucc⟩

def last (T : A.base) : (A.core (Fin.last n)).domain :=
  ⟨T.val (Fin.last n), T.property (Fin.last n)⟩

def snoc (S : A.init.base) (t : (A.core (Fin.last n)).domain) : A.base :=
  ⟨Fin.snoc S.val t.val, by
    intro i
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simpa [Region.init, Fin.init] using S.property j⟩

@[simp] theorem head_snoc (S : A.init.base) (t : (A.core (Fin.last n)).domain) :
    head A (snoc A S t) = S :=
  Subtype.ext (by simp [head, snoc])

@[simp] theorem last_snoc (S : A.init.base) (t : (A.core (Fin.last n)).domain) :
    last A (snoc A S t) = t :=
  Subtype.ext (by simp [last, snoc])

def curryTerm (α : Index G) : Curried A G :=
  let β : Index (Fin.init G) := ⟨Fin.init α.val, fun i => α.property i.castSucc⟩
  Ser.term _ (A.core (Fin.last n)) (α.property (Fin.last n))
    (fromPoly A.init (Fin.init G) (Finsupp.single β 1))

def curryPoly : (Index G →₀ ℂ) →ₗ[ℂ] Curried A G :=
  Finsupp.linearCombination ℂ (curryTerm A G)

def evalCurry (T : A.base) : Curried A G →L[ℂ] ℂ :=
  (point A.init (Fin.init G) (head A T)).comp (Ser.point _ _ _ (last A T))

private theorem eval_curryPoly (T : A.base) (p : Index G →₀ ℂ) :
    evalCurry A G T (curryPoly A G p) = point A G T (fromPoly A G p) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single α x =>
    rw [curryPoly, Finsupp.linearCombination_single, map_smul, point_single, liftPower_init]
    simp [evalCurry, curryTerm, head, last]

theorem curryPoly_bound (p : Index G →₀ ℂ) :
    ‖curryPoly A G p‖ ≤ 1 * ‖fromPoly A G p‖ := by
  rw [one_mul]
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
  intro t
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
  intro S
  have he := eval_curryPoly A G (snoc A S t) p
  rw [evalCurry, ContinuousLinearMap.comp_apply, head_snoc, last_snoc] at he
  change ‖point _ _ S (Ser.point _ _ _ t (curryPoly A G p))‖ ≤ _
  rw [he]
  exact norm_point _ _ _ _

/-- The last-coordinate power expansion with coefficients in the smaller
product closure. This uses only density and completeness. -/
def curry : ProductSer A G →L[ℂ] Curried A G :=
  (curryPoly A G).extendOfNorm (fromPoly A G)

theorem eval_curry (T : A.base) (f : ProductSer A G) :
    evalCurry A G T (curry A G f) = point A G T f := by
  refine (dense A G).induction_on f (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro p
  rw [curry, LinearMap.extendOfNorm_eq (dense A G) ⟨1, curryPoly_bound A G⟩]
  exact eval_curryPoly A G T p

theorem curry_injective : Function.Injective (curry A G) :=
  fun _ _ he => point_ext fun T => by rw [← eval_curry, ← eval_curry, he]

/-- A continuous coefficient operator with codomain the lower-dimensional
pure product closure. -/
def coeff (a : ℝ) : ProductSer A G →L[ℂ] ProductSer A.init (Fin.init G) :=
  (Ser.coeff _ _ _ a).comp (curry A G)

theorem coeff_outside {a : ℝ} (ha : a ∉ (G (Fin.last n)).points) (f : ProductSer A G) :
    coeff A G a f = 0 :=
  Ser.coeff_outside ha (curry A G f)

theorem eq_zero_of_coeff {f : ProductSer A G}
    (h : ∀ a ∈ (G (Fin.last n)).points, coeff A G a f = 0) : f = 0 := by
  apply curry_injective A G
  rw [map_zero]
  exact Ser.eq_zero_of_coeff_eq_zero h

end ProductSer
end Dulac.Algebra
