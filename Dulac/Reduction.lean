module

public import Dulac.ReturnMap.Word
public import Dulac.Geometry.Accumulation

@[expose] public section

namespace Dulac.ReturnMap

open Filter Dulac.Geometry

/-- The §8.5 deduction, explicitly conditional on the geometric and
analytic results for a common alphabet of return words. -/
theorem dulacFiniteness_of_returns (Words : (ℝ → ℝ) → Prop)
    (extract : ∀ (P Q : Poly), IsRelPrime P Q → ∀ w : Form P Q, Accumulation w →
      ∃ W, Words W ∧ ∃ᶠ x in right, IsolatedFixed W x)
    (sign : ∀ W, Words W → Trichotomy W) : DulacFiniteness := by
  apply dulacFiniteness_of_no_accumulation
  intro P Q hr w a
  obtain ⟨W, hW, hx⟩ := extract P Q hr w a
  exact hx (sign W hW).no_isolated_fixed

/-- A precise pair of remaining tasks for an alphabet. The same alphabet
must work for extraction and for the construction of the representations. -/
def Extraction (A : Set Letter) : Prop :=
  ∀ (P Q : Poly), IsRelPrime P Q → ∀ w : Form P Q, Accumulation w →
    ∃ l : Word, (∀ i ∈ l, i ∈ A) ∧ ∃ᶠ x in right, IsolatedFixed (Word.run l) x

theorem dulacFiniteness_of_balanced {A : Set Letter} (hex : Extraction A)
    (hrep : Word.BalancedRepresentations A) : DulacFiniteness := by
  apply dulacFiniteness_of_no_accumulation
  intro P Q hr w a
  obtain ⟨l, hl, hx⟩ := hex P Q hr w a
  exact hx (Word.trichotomy hrep l hl).no_isolated_fixed

end Dulac.ReturnMap
