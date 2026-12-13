module

public import Dulac.Algebra.Monomial

@[expose] public section

/-!
# Finite convolution and collision fibres

Both arguments use nonnegative exponents. For monomial substitution, a
positive entry in each source row bounds that source coordinate in the
inverse image of a given target exponent.
-/

noncomputable section

open scoped NNReal

namespace Dulac.Algebra

variable {m n : ℕ} (G : Grids n)

def InGrid (α : Exponent n) : Prop := ∀ i, (α i : ℝ) ∈ (G i).points

theorem finite_grid_box (b : Exponent n) :
    {α | InGrid G α ∧ α ≤ b}.Finite := by
  refine (Set.Finite.pi' (fun i => (ProductSer.lowNN (G i) ((b i : ℝ) + 1)).finite_toSet)).subset ?_
  intro α h i
  exact ProductSer.mem_lowNN.mpr ⟨h.1 i, (NNReal.coe_le_coe.mpr (h.2 i)).trans_lt (lt_add_one _)⟩

theorem finite_pairs (α : Exponent n) :
    {x : Exponent n × Exponent n | InGrid G x.1 ∧ InGrid G x.2 ∧ x.1 + x.2 = α}.Finite := by
  refine ((finite_grid_box G α).prod (finite_grid_box G α)).subset ?_
  rintro ⟨a, b⟩ ⟨ha, hb, he⟩
  subst α
  exact ⟨⟨ha, fun _ => le_add_of_nonneg_right zero_le⟩,
    ⟨hb, fun _ => le_add_of_nonneg_left zero_le⟩⟩

def pairs (α : Exponent n) : Finset (Exponent n × Exponent n) :=
  (finite_pairs G α).toFinset

theorem mem_pairs {α : Exponent n} {p : Exponent n × Exponent n} :
    p ∈ pairs G α ↔ InGrid G p.1 ∧ InGrid G p.2 ∧ p.1 + p.2 = α :=
  Set.Finite.mem_toFinset _

variable (M : Rows m n) (hM : ∀ i, ∃ j, 0 < M i j) (G : Grids m)

include hM in
theorem finite_fibre (β : Exponent n) :
    {α | InGrid G α ∧ transfer M α = β}.Finite := by
  choose j hj using hM
  refine (finite_grid_box G (fun i => β (j i) / M i (j i))).subset fun α h => ⟨h.1, fun i => ?_⟩
  refine (le_div_iff₀ (hj i)).mpr ?_
  rw [← h.2]
  exact Finset.single_le_sum (f := fun u => α u * M u (j i)) (fun _ _ => zero_le)
    (Finset.mem_univ i)

def fibre (β : Exponent n) : Finset (Exponent m) := (finite_fibre M hM G β).toFinset

theorem mem_fibre {β : Exponent n} {α : Exponent m} :
    α ∈ fibre M hM G β ↔ InGrid G α ∧ transfer M α = β :=
  Set.Finite.mem_toFinset _

end Dulac.Algebra
