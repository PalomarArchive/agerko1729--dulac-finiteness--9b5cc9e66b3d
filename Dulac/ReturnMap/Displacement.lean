module

public import Dulac.Algebra.Chamber
public import Dulac.ReturnMap.Endpoint

@[expose] public section

/-!
# Sign of a displacement represented on a separated graph, (6.34)

The complex numerator need only have real values on the physical graph.
Its coefficients and its values off that graph may be complex.
-/

namespace Dulac.ReturnMap

open Filter Dulac.Algebra
open scoped Topology

/-- Equation (6.34), multiplied through by the positive denominator. -/
def Represented (W : ℝ → ℝ) : Prop :=
  ∃ (n : ℕ) (y : ℝ → Point n) (b : Exponent n) (N : Point n → ℂ) (F : Exponent n → ℂ),
    Tendsto y right (orthant n) ∧ Separated right y ∧ Expands N F ∧
    ∀ᶠ s in right, N (y s) = ((W s - s) * monomial (y s) b : ℝ)

theorem Represented.trichotomy {W : ℝ → ℝ} (h : Represented W) : Trichotomy W := by
  obtain ⟨n, y, b, N, F, ht, hs, hN, he⟩ := h
  have hp := (ht.eventually (eventually_pos n)).mono fun _ hx => monomial_pos hx b
  have hr : ∀ᶠ s in right, (N (y s)).im = 0 := he.mono fun s h => by rw [h]; rfl
  have ha : ∀ᶠ s in right, (N (y s)).re = (W s - s) * monomial (y s) b :=
    he.mono fun _ h => congrArg Complex.re h
  rcases hN.trichotomy ht hs hr with h0 | hpos | hneg
  · left
    filter_upwards [ht.eventually h0, ha, hp] with x hx heq hpos
    have hm : (W x - x) * monomial (y x) b = 0 := heq.symm.trans (congrArg Complex.re hx)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hpos.ne')
  · right; left
    filter_upwards [hpos, ha, hp] with x hx heq hpos
    rw [heq] at hx
    exact sub_pos.mp (pos_of_mul_pos_left hx hpos.le)
  · right; right
    filter_upwards [hneg, ha, hp] with x hx heq hpos
    rw [heq] at hx
    exact sub_neg.mp (neg_of_mul_neg_left hx hpos.le)

/-- Uniform closures on products of winding cores give such a representation
without a separate quasianalyticity assumption. -/
theorem represented_of_product {n : ℕ} {A : Region n} {G : Grids n}
    (d : Point n) (N : ProductSer A G) (b : Exponent n) {y : ℝ → Point n} {W : ℝ → ℝ}
    (ht : Tendsto y right (orthant n)) (hs : Separated right y)
    (he : ∀ᶠ s in right, ProductSer.values d N (y s) = ((W s - s) * monomial (y s) b : ℝ)) :
    Represented W :=
  ⟨_, y, b, _, _, ht, hs, ProductSer.expands d N, he⟩

/-- Equation (6.34) with a genuine chamber numerator in the sense of Definition 4.16. -/
def ChamberRepresentation (W : ℝ → ℝ) : Prop :=
  ∃ (n : ℕ) (y : ℝ → Point n) (b : Exponent n) (N : Point n → ℂ),
    Tendsto y right (orthant n) ∧ Separated right y ∧ InChamber N ∧
    ∀ᶠ s in right, N (y s) = ((W s - s) * monomial (y s) b : ℝ)

theorem ChamberRepresentation.represented {W : ℝ → ℝ} (h : ChamberRepresentation W) :
    Represented W := by
  obtain ⟨n, y, b, N, ht, hs, hN, he⟩ := h
  exact ⟨n, y, b, N, hN.expansion, ht, hs, hN.expands, he⟩

theorem ChamberRepresentation.trichotomy {W : ℝ → ℝ} (h : ChamberRepresentation W) :
    Trichotomy W := h.represented.trichotomy

end Dulac.ReturnMap
