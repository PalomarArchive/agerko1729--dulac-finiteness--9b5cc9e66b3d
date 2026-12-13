module

public import Dulac.Algebra.Family
public import Dulac.Algebra.Target

@[expose] public section

/-!
# Contractive changes of domain

The transfer of monomials and the simultaneous core and summand inclusions
suffice to pull back an entire weighted presentation without increasing its
cost. This includes restriction, changing the direction and monomial maps.
-/

noncomputable section

open scoped NNReal BoundedContinuousFunction

namespace Dulac.Algebra

variable {m n : ℕ} {A : Region m} {B : Region n} {G : Grids m} {H : Grids n}

/-- The data for a pullback of generalized powers, permitting collisions. -/
structure PowerMap (G : Grids m) (H : Grids n) where
  map : CPoint n → CPoint m
  analytic : ∀ T, AnalyticAt ℂ map T
  expo : Index G → Index H
  scale : Index G → ℂ
  action : ∀ α T, liftPower α.val (map T) = scale α * liftPower (expo α).val T

namespace PowerMap

variable (M : PowerMap G H)

def poly (B : Region n) : (Index G →₀ ℂ) →ₗ[ℂ] ProductSer B H :=
  Finsupp.linearCombination ℂ fun α =>
    ProductSer.fromPoly B H (Finsupp.single (M.expo α) (M.scale α))

theorem point_poly (h : Set.MapsTo M.map B.base A.base)
    (T : B.base) (p : Index G →₀ ℂ) :
    ProductSer.point B H T (M.poly B p) =
      ProductSer.point A G ⟨M.map T.val, h T.property⟩ (ProductSer.fromPoly A G p) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single α x =>
    rw [poly, Finsupp.linearCombination_single, map_smul, ProductSer.point_single,
      ProductSer.point_single, M.action, smul_eq_mul]

private theorem poly_bound (h : Set.MapsTo M.map B.base A.base) (p : Index G →₀ ℂ) :
    ‖M.poly B p‖ ≤ 1 * ‖ProductSer.fromPoly A G p‖ := by
  rw [one_mul]
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun T => ?_
  change ‖ProductSer.point B H T (M.poly B p)‖ ≤ _
  rw [M.point_poly h]
  exact ProductSer.norm_point _ _ _ _

def onCore (_h : Set.MapsTo M.map B.base A.base) : ProductSer A G →L[ℂ] ProductSer B H :=
  (M.poly B).extendOfNorm (ProductSer.fromPoly A G)

theorem onCore_poly (h : Set.MapsTo M.map B.base A.base) (p : Index G →₀ ℂ) :
    M.onCore h (ProductSer.fromPoly A G p) = M.poly B p :=
  LinearMap.extendOfNorm_eq (ProductSer.dense A G) ⟨1, M.poly_bound h⟩ p

theorem point_core (h : Set.MapsTo M.map B.base A.base) (T : B.base) (f : ProductSer A G) :
    ProductSer.point B H T (M.onCore h f) = ProductSer.point A G ⟨M.map T.val, h T.property⟩ f := by
  refine (ProductSer.dense A G).induction_on f (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro p
  rw [M.onCore_poly]
  exact M.point_poly h T p

theorem norm_core (h : Set.MapsTo M.map B.base A.base) (f : ProductSer A G) :
    ‖M.onCore h f‖ ≤ ‖f‖ := by
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun T => ?_
  change ‖ProductSer.point B H T (M.onCore h f)‖ ≤ _
  rw [M.point_core h]
  exact ProductSer.norm_point _ _ _ _

def onPiece {U : Set (CPoint m)} {V : Set (CPoint n)} (p : Piece U A G)
    (hd : Set.MapsTo M.map V U) (hc : Set.MapsTo M.map B.base A.base) : Piece V B H where
  f := p.f ∘ M.map
  analytic := fun hγ ht => p.analytic ((M.analytic _).comp hγ) (hd ht)
  bound := p.bound
  norm_le _ hx := p.norm_le _ (hd hx)
  restriction := M.onCore hc p.restriction
  onCore T := by
    rw [M.point_core]
    exact p.onCore ⟨M.map T.val, hc T.property⟩

variable {r : ℝ} (p : Family A G r) (hθ : Real.pi / 2 < B.θ)
variable (hd : ∀ l, Set.MapsTo M.map (B.summand l) (A.summand l))
variable (hc : ∀ l, Set.MapsTo M.map (B.productCore l) (A.productCore l))

def onFamily : Family B H r where
  wide := hθ
  grows := p.grows
  term l := M.onPiece (p.term l) (hd l) (hc l)
  summable := p.summable

theorem value_family : (M.onFamily p hθ hd hc).value = p.value ∘ M.map := rfl

theorem cost_family : (M.onFamily p hθ hd hc).cost = p.cost := rfl

end PowerMap
end Dulac.Algebra
