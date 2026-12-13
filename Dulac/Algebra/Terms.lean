module

public import Dulac.Algebra.Ring
public import Dulac.Recovery.Product

@[expose] public section

/-!
# Extraction on powers

The coefficient at each exponent of a single lifted power includes
its phase in the unrotated coordinates. This identity extends
linearly to polynomials and by continuity to their closure.
-/

noncomputable section

open scoped NNReal

namespace Dulac.Algebra

variable {n : ℕ}

def phases (d : Point n) (α : Exponent n) := ∏ i, phase (α i) (d i)

theorem phases_init (d : Point (n + 1)) (α : Exponent (n + 1)) :
    phases d α = phase (α (Fin.last n)) (d (Fin.last n)) * phases (Fin.init d) (Fin.init α) := by
  rw [phases, Fin.prod_univ_castSucc, mul_comm]
  rfl

theorem phases_zero (α : Exponent n) : phases 0 α = 1 := by
  simp [phases, phase, Recovery.power]

theorem phases_ne_zero (d : Point n) (α : Exponent n) : phases d α ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => phase_ne_zero _ _

def Index.init {G : Grids (n + 1)} (α : Index G) : Index (Fin.init G) :=
  ⟨Fin.init α.val, fun i => α.property i.castSucc⟩

namespace ProductSer

open Recovery

variable (A : Region (n + 1)) {G : Grids (n + 1)}

theorem curry_term (α : Index G) (z : ℂ) :
    curry A G (term A α z) = Ser.term _ (A.core (Fin.last n)) (α.property (Fin.last n))
      (term A.init α.init z) := by
  apply Ser.point_ext
  intro t
  apply point_ext
  intro S
  have he := eval_curry A G (snoc A S t) (term A α z)
  rw [evalCurry, ContinuousLinearMap.comp_apply, head_snoc, last_snoc, point_term, liftPower_init] at he
  rw [he, Ser.point_term, map_smul, point_term, smul_eq_mul]
  simp only [snoc, Fin.snoc_last, Fin.init_snoc, Index.init]
  ring

theorem coeff_term (α : Index G) (z : ℂ) (a : ℝ) :
    coeff A G a (term A α z) =
      if a = (α.val (Fin.last n) : ℝ) then term A.init α.init z else 0 := by
  rw [coeff, ContinuousLinearMap.comp_apply, curry_term, Ser.coeff_term]

theorem full_term {A : Region n} {G : Grids n} (d : Point n) (α : Exponent n) (β : Index G) (z : ℂ) :
    full A G d α (term A β z) = if α = β.val then phases d α * z else 0 := by
  induction n with
  | zero =>
    simp [full, point_term, liftPower, phases, Subsingleton.elim α β.val]
  | succ n ih =>
    rw [full, ContinuousLinearMap.comp_apply, dirCoeff, smul_apply, map_smul, smul_eq_mul, coeff_term]
    by_cases he : α (Fin.last n) = β.val (Fin.last n)
    · rw [ite_eq_left (congrArg NNReal.toReal he), ih]
      have heq : Fin.init α = β.init.val ↔ α = β.val := by
        constructor
        · intro h
          rw [← Fin.snoc_init_self α, ← Fin.snoc_init_self β.val, he, h]
          rfl
        · intro h; rw [h]; rfl
      by_cases hx : α = β.val
      · rw [ite_eq_left (heq.mpr hx), ite_eq_left hx, phases_init, mul_assoc]
      · rw [ite_eq_right (mt heq.mp hx), ite_eq_right hx, mul_zero]
    · have hn : α ≠ β.val := fun h => he (congrFun h _)
      rw [ite_eq_right (fun h => he (NNReal.coe_injective h)), map_zero, mul_zero, ite_eq_right hn]

theorem full_phase {A : Region n} {G : Grids n} (d : Point n) (α : Exponent n) (f : ProductSer A G) :
    full A G d α f = phases d α * full A G 0 α f := by
  refine term_induction (P := fun f => full A G d α f = phases d α * full A G 0 α f)
    (isClosed_eq (by fun_prop) (by fun_prop)) (by simp) ?_ ?_ f
  · intro f g hf hg
    rw [map_add, map_add, mul_add, hf, hg]
  · intro β z
    simp [full_term, phases_zero, mul_ite]

theorem full_outside {A : Region n} {G : Grids n} (d : Point n) {α : Exponent n}
    (hα : ¬ ∀ i, (α i : ℝ) ∈ (G i).points) (f : ProductSer A G) : full A G d α f = 0 := by
  refine term_induction (P := fun f => full A G d α f = 0)
    (isClosed_eq (by fun_prop) continuous_const) (by simp) ?_ ?_ f
  · intro f g hf hg
    rw [map_add, hf, hg, zero_add]
  · intro β z
    rw [full_term, ite_eq_right (fun e : α = β.val => hα (e ▸ β.property))]

end ProductSer

theorem PowerMap.onCore_term {m : ℕ} {A : Region m} {B : Region n} {G : Grids m} {H : Grids n}
    (M : PowerMap G H) (h : Set.MapsTo M.map B.base A.base) (α : Index G) (z : ℂ) :
    M.onCore h (ProductSer.term A α z) = ProductSer.term B (M.expo α) (z * M.scale α) := by
  apply ProductSer.point_ext
  intro T
  rw [M.point_core, ProductSer.point_term, ProductSer.point_term, M.action, mul_assoc]

theorem PowerMap.full_identity {A B : Region n} {G H : Grids n} (hG : GridSubset G H)
    (h : Set.MapsTo (PowerMap.identity hG).map B.base A.base)
    (d : Point n) (α : Exponent n) (f : ProductSer A G) :
    ProductSer.full B H d α ((PowerMap.identity hG).onCore h f) = ProductSer.full A G d α f := by
  refine ProductSer.term_induction (P := fun f => ProductSer.full B H d α
    ((PowerMap.identity hG).onCore h f) = ProductSer.full A G d α f)
    (isClosed_eq (by fun_prop) (by fun_prop)) (by simp) ?_ ?_ f
  · intro f g hf hg
    rw [map_add, map_add, map_add, hf, hg]
  · intro β z
    rw [PowerMap.onCore_term]
    simp [ProductSer.full_term, PowerMap.identity]

namespace Family

variable {A : Region n} {G : Grids n} {r : ℝ} (p : Family A G r)

theorem full_toCore (d : Point n) (α : Exponent n) {i l : ℕ} (hi : i ≤ l) :
    ProductSer.full (A.deep l) G d α (p.toCore l i) = p.fullPart d α i := by
  rw [toCore, dite_eq_left hi]
  exact PowerMap.full_identity (A := A.deep i) (B := A.deep l)
    (fun _ => Set.Subset.rfl) (A.productCore_antitone hi) d α _

theorem full_outside (d : Point n) {α : Exponent n} (hα : ¬ ∀ i, (α i : ℝ) ∈ (G i).points) :
    p.full d α = 0 := by
  simp only [full, fullPart, ProductSer.full_outside d hα, tsum_zero]

theorem full_phase (d : Point n) (α : Exponent n) :
    p.full d α = phases d α * p.full 0 α := by
  rw [full, full, ← tsum_mul_left]
  exact tsum_congr fun l => ProductSer.full_phase d α (p.term l).restriction

end Family
end Dulac.Algebra
