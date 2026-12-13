module

public import Dulac.Algebra.Permute

@[expose] public section

/-!
# Division by a monomial

The recovered expansion gives both the divisibility criterion and
the expansion of the quotient, with no change of the physical germ.
-/

noncomputable section

open Filter Topology
open scoped NNReal

namespace Dulac.Algebra

variable {n : ℕ}

theorem monomial_add {x : Point n} (hx : ∀ i, 0 < x i) (α β : Exponent n) :
    monomial x (α + β) = monomial x α * monomial x β := by
  simp only [monomial, Pi.add_apply, NNReal.coe_add, Real.rpow_add (hx _), Finset.prod_mul_distrib]

theorem quotient_add (α β : Exponent n) (f : Point n → ℂ) :
    quotient β (quotient α f) =ᶠ[orthant n] quotient (α + β) f := by
  filter_upwards [eventually_pos n] with x hx
  simp [quotient, physicalPower, monomial_add hx, div_div]

namespace InChamber

variable {f : Point n → ℂ}

private def Divides (α : Exponent n) : Prop :=
  ∀ (f : Point n → ℂ) (hf : InChamber f), (∀ β, hf.expansion β ≠ 0 → α ≤ β) →
    InChamber (quotient α f)

private theorem divides_zero : Divides (0 : Exponent n) := by
  intro f hf _
  apply hf.congr
  exact Eventually.of_forall fun x => by simp [quotient, physicalPower, Dulac.Algebra.monomial]

private theorem divides_add {α β : Exponent n} (ha : Divides α) (hb : Divides β) :
    Divides (α + β) := by
  intro f hf h
  have hq := ha f hf fun γ hγ => (le_self_add.trans (h γ hγ))
  have hle : ∀ γ, hq.expansion γ ≠ 0 → β ≤ γ := by
    intro γ hγ
    rw [hf.expansion_quotient hq] at hγ
    exact le_of_add_le_add_left (h _ hγ)
  exact (hb _ hq hle).congr (quotient_add α β f)

private theorem divides_single (i : Fin n) (a : ℝ≥0) : Divides (Pi.single i a) := by
  intro f hf h
  apply hf.divide_coord i a
  intro β hb
  by_contra hn
  exact hb.not_ge (by simpa using h β hn i)

theorem divide (hf : InChamber f) (α : Exponent n)
    (h : ∀ β, hf.expansion β ≠ 0 → α ≤ β) : InChamber (quotient α f) := by
  have hh : ∀ s : Finset (Fin n), Divides (∑ i ∈ s, Pi.single i (α i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact divides_zero
    | insert i s hi ih => rw [Finset.sum_insert hi]; exact divides_add (divides_single i _) ih
  have he : ∑ i, Pi.single i (α i) = α := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hd := hh Finset.univ
  rw [he] at hd
  exact hd f hf h

theorem support_of_divide (hf : InChamber f) {α : Exponent n} (hq : InChamber (quotient α f))
    (β : Exponent n) (hb : hf.expansion β ≠ 0) : α ≤ β := by
  by_contra hn
  apply hb
  have he := ((power α).mul hq).expansion_congr hf (quotient_cancel α f)
  obtain ⟨D, hD⟩ := (power α).common hq
  rw [← he, expansion_mul (power α) hq hD]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hh : p.1 ≠ α := fun h =>
    hn (h ▸ (le_self_add.trans_eq ((mem_pairs _).mp hp).2.2))
  rw [expansion_power, ite_eq_right hh, zero_mul]

theorem divide_iff (hf : InChamber f) (α : Exponent n) :
    InChamber (quotient α f) ↔ ∀ β, hf.expansion β ≠ 0 → α ≤ β :=
  ⟨hf.support_of_divide, hf.divide α⟩

end InChamber
end Dulac.Algebra
