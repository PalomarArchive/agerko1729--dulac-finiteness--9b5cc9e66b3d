module

public import Dulac.Algebra.Translation
public import Dulac.Algebra.Circle

@[expose] public section

/-!
# A holomorphic parameter in a logarithmic translation

Extraction is performed on the independent summand domains. On the
shrinking product cores the translation acts diagonally on powers,
so extraction preserves the grid and computes the full expansion.
-/

noncomputable section

open Filter Topology Metric
open scoped NNReal

namespace Dulac.Algebra

variable {n : ℕ} {A B : Region n} {G : Grids n} {r : ℝ}

theorem PowerMap.full_translate {e : CPoint n} (h : Set.MapsTo (PowerMap.translate G e).map B.base A.base)
    (d : Point n) (α : Exponent n) (f : ProductSer A G) :
    ProductSer.full B G d α ((PowerMap.translate G e).onCore h f) =
      liftPower α e * ProductSer.full A G d α f := by
  refine ProductSer.term_induction (P := fun f => ProductSer.full B G d α
    ((PowerMap.translate G e).onCore h f) = liftPower α e * ProductSer.full A G d α f)
    (isClosed_eq (by fun_prop) (by fun_prop)) (by simp) ?_ ?_ f
  · intro f g hf hg
    rw [map_add, map_add, map_add, mul_add, hf, hg]
  · intro β z
    rw [PowerMap.onCore_term, ProductSer.full_term, ProductSer.full_term]
    by_cases he : α = β.val <;> simp [PowerMap.translate, he, mul_comm, mul_left_comm, mul_assoc]

abbrev outerDisk := ball (0 : ℂ) 2

theorem closedBall_subset_disk : closedBall (0 : ℂ) 1 ⊆ outerDisk :=
  closedBall_subset_ball (by norm_num)

theorem sphere_subset_disk : Circle.S ⊆ outerDisk :=
  sphere_subset_closedBall.trans closedBall_subset_disk

structure ShiftFamily (A B : Region n) (e : ℂ → CPoint n) : Prop where
  wide : Real.pi / 2 < B.θ
  analytic : AnalyticOnNhd ℂ e outerDisk
  lands : ∀ z ∈ outerDisk, Region.Translation A B (e z)

namespace ShiftFamily

variable {e : ℂ → CPoint n} (h : ShiftFamily A B e) (p : Family A G r) (l : ℕ)

include h in
theorem coreMaps {z : ℂ} (hz : z ∈ outerDisk) :
    Set.MapsTo (PowerMap.translate G (e z)).map (B.deep l).base (A.deep l).base :=
  (h.lands z hz).core l

def core (z : ℂ) : ProductSer (B.deep l) G := by
  classical
  exact if hz : z ∈ outerDisk then
    (PowerMap.translate G (e z)).onCore (h.coreMaps l hz) (p.term l).restriction else 0

theorem point_core (T : (B.deep l).base) {z : ℂ} (hz : z ∈ outerDisk) :
    ProductSer.point (B.deep l) G T (h.core p l z) = (p.term l).f (T.val + e z) := by
  rw [core, dite_eq_left hz, PowerMap.point_core, ← (p.term l).onCore]
  rfl

theorem full_core (d : Point n) (α : Exponent n) {z : ℂ} (hz : z ∈ outerDisk) :
    ProductSer.full (B.deep l) G d α (h.core p l z) = liftPower α (e z) * p.fullPart d α l := by
  rw [core, dite_eq_left hz, PowerMap.full_translate]
  rfl

include h in
theorem analytic_parameter {T : CPoint n} (hT : T ∈ B.summand l) :
    AnalyticOnNhd ℂ (fun z => (p.term l).f (T + e z)) outerDisk :=
  fun z hz => (p.term l).analytic (analyticAt_const.add (h.analytic z hz)) ((h.lands z hz).summand l hT)

include h in
theorem norm_parameter {T : CPoint n} (hT : T ∈ B.summand l) {z : ℂ} (hz : z ∈ outerDisk) :
    ‖(p.term l).f (T + e z)‖ ≤ (p.term l).bound :=
  (p.term l).norm_le _ ((h.lands z hz).summand l hT)

theorem analytic_core : AnalyticOnNhd ℂ (h.core p l) outerDisk := by
  have he : Norming (ProductSer.point (B.deep l) G) :=
    fun _ _ hC hv => (BoundedContinuousFunction.norm_le hC).mpr hv
  intro z hz
  refine he.analyticAt (M := (p.term l).bound) isOpen_ball ?_ ?_ hz
  · intro T
    exact (h.analytic_parameter p l (B.productCore_subset_summand l T.property)).differentiableOn.congr
      fun z hz => h.point_core p l T hz
  · intro T z hz
    rw [h.point_core p l T hz]
    exact h.norm_parameter p l (B.productCore_subset_summand l T.property) hz

def term (k : ℕ) : Piece (B.summand l) (B.deep l) G where
  f T := Circle.coeff (fun z => (p.term l).f (T + e z)) k
  analytic := by
    refine Circle.analytic_coeff _ (fun _ hT => (h.analytic_parameter p l hT).continuousOn.mono sphere_subset_disk)
      (fun _ hT _ hz => h.norm_parameter p l hT (sphere_subset_disk hz)) (B.isOpen_summand l) ?_ k
    intro z hz γ t hγ ht
    exact (p.term l).analytic (hγ.add analyticAt_const) ((h.lands z (sphere_subset_disk hz)).summand l ht)
  bound := (p.term l).bound
  norm_le _ hT := Circle.norm_coeff (fun _ hz => h.norm_parameter p l hT (sphere_subset_disk hz)) k
  restriction := Circle.coeff (h.core p l) k
  onCore T := by
    rw [Circle.map_coeff _ ((h.analytic_core p l).continuousOn.mono sphere_subset_disk)]
    exact Circle.coeff_congr (fun z hz => (h.point_core p l T (sphere_subset_disk hz)).symm) k

def coeff (k : ℕ) : Family B G r where
  wide := h.wide
  grows := p.grows
  term l := h.term p l k
  summable := p.summable

theorem cost_coeff (k : ℕ) : (h.coeff p k).cost = p.cost := rfl

theorem fullPart_coeff (d : Point n) (α : Exponent n) (k : ℕ) :
    (h.coeff p k).fullPart d α l = Circle.coeff (fun z => liftPower α (e z)) k * p.fullPart d α l := by
  change ProductSer.full _ _ _ _ (Circle.coeff (h.core p l) k) = _
  rw [Circle.map_coeff _ ((h.analytic_core p l).continuousOn.mono sphere_subset_disk)]
  rw [Function.comp_def, Circle.coeff_congr (fun _ hz => h.full_core p l d α (sphere_subset_disk hz))]
  have he (a : ℂ) (f : ℂ → ℂ) : Circle.coeff (fun z => f z * a) k = Circle.coeff f k * a := by
    unfold Circle.coeff
    simp only [smul_eq_mul, mul_comm _ a, mul_left_comm _ a, circleIntegral.integral_const_mul]
  exact he _ _

theorem full_coeff (d : Point n) (α : Exponent n) (k : ℕ) :
    (h.coeff p k).full d α = Circle.coeff (fun z => liftPower α (e z)) k * p.full d α := by
  rw [Family.full, Family.full, ← tsum_mul_left]
  exact tsum_congr fun l => h.fullPart_coeff p l d α k

theorem hasSum {T : CPoint n} (hT : T ∈ B.common) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k => z ^ k * (h.coeff p k).value T) (p.value (T + e z)) := by
  let F := fun l k => z ^ k * (h.term p l k).f T
  have hs (l : ℕ) : HasSum (F l) ((p.term l).f (T + e z)) :=
    Circle.hasSum ((h.analytic_parameter p l (B.common_subset_summand l hT)).differentiableOn.mono
      closedBall_subset_disk) hz
  have hu := summable_geometric_of_lt_one (norm_nonneg z) hz
  have hb : Summable (fun a : ℕ × ℕ => (p.term a.1).bound * ‖z‖ ^ a.2) := by
    refine (summable_prod_of_nonneg (f := fun a : ℕ × ℕ => (p.term a.1).bound * ‖z‖ ^ a.2)
      (fun a => mul_nonneg (p.bound_nonneg a.1) (pow_nonneg (norm_nonneg z) a.2))).mpr
      ⟨fun l => hu.mul_left (p.term l).bound, ?_⟩
    simp only [tsum_mul_left]
    exact p.summable_bound.mul_right _
  have hF : Summable (Function.uncurry F) := by
    refine hb.of_norm_bounded fun ⟨l, k⟩ => ?_
    change ‖z ^ k * (h.term p l k).f T‖ ≤ _
    rw [norm_mul, norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right ((h.term p l k).norm_le T (B.common_subset_summand l hT))
      (pow_nonneg (norm_nonneg z) k)
  have he : ∑' k, ∑' l, F l k = p.value (T + e z) := hF.tsum_comm.trans (tsum_congr fun l => (hs l).tsum_eq)
  rw [← he]
  exact hF.prod_symm.prod.hasSum.congr_fun fun k => tsum_mul_left.symm

end ShiftFamily
end Dulac.Algebra
