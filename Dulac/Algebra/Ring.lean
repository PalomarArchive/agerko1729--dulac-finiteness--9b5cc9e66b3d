module

public import Dulac.Algebra.Linear
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

@[expose] public section

/-!
# Multiplication on independent domains

We use the Cauchy product of the summands, with index `i + j`. Its domains
and cores lie in those at both indices and the weighted cost is exactly
the product of the two majorant costs.
-/

noncomputable section

open Filter Topology
open scoped NNReal BoundedContinuousFunction

namespace Dulac.Algebra

variable {n : ℕ} {A : Region n} {G : Grids n}

theorem liftPower_add (α β : Exponent n) (T : CPoint n) :
    liftPower (α + β) T = liftPower α T * liftPower β T := by
  simp [liftPower, Recovery.power_add, Finset.prod_mul_distrib]

def indexAdd (hG : ∀ i, Generated (G i)) (α β : Index G) : Index G :=
  ⟨α.val + β.val, fun i => (hG i).add_mem (α.property i) (β.property i)⟩

namespace ProductSer

def term (A : Region n) {G : Grids n} (α : Index G) (z : ℂ) : ProductSer A G :=
  fromPoly A G (Finsupp.single α z)

@[simp] theorem point_term (T : A.base) (α : Index G) (z : ℂ) :
    point A G T (term A α z) = z * liftPower α.val T.val :=
  point_single A G T α z

theorem term_induction {P : ProductSer A G → Prop} (hc : IsClosed {f | P f})
    (h0 : P 0) (hadd : ∀ f g, P f → P g → P (f + g))
    (hp : ∀ α z, P (term A α z)) (f : ProductSer A G) : P f := by
  refine (dense A G).induction_on f hc ?_
  intro p
  induction p using Finsupp.induction_linear with
  | zero => simpa using h0
  | add p q hg hh => rw [map_add]; exact hadd _ _ hg hh
  | single α z => exact hp α z

variable (hG : ∀ i, Generated (G i))

theorem mul_term_val (α β : Index G) (z w : ℂ) :
    (term A α z).val * (term A β w).val = (term A (indexAdd hG α β) (z * w)).val := by
  ext T
  change point A G T (term A α z) * point A G T (term A β w) =
    point A G T (term A (indexAdd hG α β) (z * w))
  simp only [point_term, indexAdd, liftPower_add]
  ring

include hG in
theorem mul_mem (f g : ProductSer A G) : f.val * g.val ∈ ProductSer A G := by
  have hc : IsClosed ((ProductSer A G) : Set (A.base →ᵇ ℂ)) := isClosed_closure
  refine term_induction (P := fun f : ProductSer A G => f.val * g.val ∈ ProductSer A G)
    (hc.preimage (continuous_subtype_val.mul continuous_const)) (by simp) ?_ ?_ f
  · intro u v hu hv
    simpa only [Submodule.coe_add, add_mul] using (ProductSer A G).add_mem hu hv
  · intro α z
    refine term_induction (P := fun g : ProductSer A G => (term A α z).val * g.val ∈ ProductSer A G)
      (hc.preimage (continuous_const.mul continuous_subtype_val)) (by simp) ?_ ?_ g
    · intro u v hu hv
      simpa only [Submodule.coe_add, mul_add] using (ProductSer A G).add_mem hu hv
    · intro β w
      rw [mul_term_val hG]
      exact Subtype.property _

def product (f g : ProductSer A G) : ProductSer A G := ⟨f.val * g.val, mul_mem hG f g⟩

@[simp] theorem point_product (T : A.base) (f g : ProductSer A G) :
    point A G T (product hG f g) = point A G T f * point A G T g := rfl

theorem norm_product (f g : ProductSer A G) : ‖product hG f g‖ ≤ ‖f‖ * ‖g‖ :=
  norm_mul_le f.val g.val

end ProductSer

namespace Family

variable {r : ℝ} (p q : Family A G r)

/-- Restrict a summand to a deeper product core. -/
def toCore (l i : ℕ) : ProductSer (A.deep l) G :=
  if hi : i ≤ l then (PowerMap.identity (G := G) (fun _ => Set.Subset.rfl)).onCore
    (A := A.deep i) (B := A.deep l) (A.productCore_antitone hi) (p.term i).restriction else 0

theorem point_toCore {i l : ℕ} (hi : i ≤ l) (T : (A.deep l).base) :
    ProductSer.point _ _ T (p.toCore l i) = (p.term i).f T.val := by
  rw [toCore, dite_eq_left hi]
  let I : PowerMap G G := PowerMap.identity (fun _ => Set.Subset.rfl)
  have h : Set.MapsTo I.map (A.deep l).base (A.deep i).base := A.productCore_antitone hi
  exact (I.point_core h T (p.term i).restriction).trans ((p.term i).onCore _).symm

def envelope (l : ℕ) :=
  ∑ i ∈ Finset.range (l + 1), (p.term i).bound * (q.term (l - i)).bound

theorem envelope_sum :
    HasSum (fun l => r ^ l * envelope p q l) (p.cost * q.cost) := by
  have hm (u : Family A G r) : Summable (fun i => ‖r ^ i * (u.term i).bound‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg ((u.bound_nonneg _).trans (u.bound_le _))]
      using u.summable
  have he := hasSum_sum_range_mul_of_summable_norm (hm p) (hm q)
  refine he.congr_fun fun l => ?_
  unfold envelope
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hpow : r ^ l = r ^ i * r ^ (l - i) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  rw [hpow]
  ring

variable (hG : ∀ i, Generated (G i))

def productTerm (l : ℕ) : Piece (A.summand l) (A.deep l) G where
  f T := ∑ i ∈ Finset.range (l + 1), (p.term i).f T * (q.term (l - i)).f T
  analytic := by
    intro γ t hγ ht
    refine Finset.analyticAt_fun_sum _ fun i hi => ?_
    exact ((p.term i).analytic hγ (A.summand_antitone (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) ht)).mul
      ((q.term (l - i)).analytic hγ (A.summand_antitone (Nat.sub_le _ _) ht))
  bound := envelope p q l
  norm_le T hT := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    exact (norm_mul_le _ _).trans (mul_le_mul
      ((p.term i).norm_le T (A.summand_antitone (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hT))
      ((q.term (l - i)).norm_le T (A.summand_antitone (Nat.sub_le _ _) hT))
      (norm_nonneg _) (p.bound_nonneg _))
  restriction := ∑ i ∈ Finset.range (l + 1), ProductSer.product hG (p.toCore l i) (q.toCore l (l - i))
  onCore T := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ProductSer.point_product, p.point_toCore (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),
      q.point_toCore (Nat.sub_le l i)]

def product : Family A G r where
  wide := p.wide
  grows := p.grows
  term := p.productTerm q hG
  summable := (envelope_sum p q).summable

theorem cost_product : (p.product q hG).cost = p.cost * q.cost :=
  (envelope_sum p q).tsum_eq

theorem value_product {T : CPoint n} (hT : T ∈ A.common) :
    (p.product q hG).value T = p.value T * q.value T :=
  (hasSum_sum_range_mul_of_summable_norm (p.summable_norm hT) (q.summable_norm hT)).tsum_eq

end Family

theorem InChamber.mul {f g : Point n → ℂ} (hf : InChamber f) (hg : InChamber g) :
    InChamber (f * g) := by
  obtain ⟨D, hD⟩ := hf.common hg
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨A, r, p, q, hm, hp, hq⟩ := hD d hd
  refine ⟨A, r, p.product q D.generated, hm, ?_⟩
  filter_upwards [hp, hq, A.eventually_common (hm.admissible hd p.wide)] with x hx hy hT
  exact (p.value_product q D.generated hT).trans (congrArg₂ (· * ·) hx hy)

end Dulac.Algebra
