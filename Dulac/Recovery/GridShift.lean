module

public import Dulac.Recovery.Grid
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Finitely many generators after translation

One may cap the count of each generator at the first integer that on
its own reaches the cutoff. Only finitely many capped count vectors
are possible, and the excess counts belong to the original grid.
-/

noncomputable section

namespace Dulac.Recovery.Grid

universe u
variable {ι : Type u} [Fintype ι] (g : ι → ℝ) (hg : ∀ i, 0 < g i)

/-- Shifts of a finitely generated grid as in Lemma 3.6. -/
theorem generated_shift (r : ℝ) :
    ∃ (J : Type u) (_ : Fintype J) (g' : J → ℝ) (hg' : ∀ i, 0 < g' i),
      (generated g hg).points ⊆ (generated g' hg').points ∧
      ∀ a ∈ (generated g hg).points, r ≤ a → a - r ∈ (generated g' hg').points := by
  classical
  choose k hk using fun i ↦ exists_nat_gt (r / g i)
  let S : Set (ι → ℕ) := {n | (∀ i, n i ≤ k i) ∧ r < count g n}
  have hs : S.Finite := (Set.Finite.pi' (fun i ↦ Set.finite_Iic (k i))).subset
    (fun _ hn ↦ hn.1)
  let : Fintype S := hs.fintype
  let h : ι ⊕ S → ℝ := Sum.elim g (fun n ↦ count g n.val - r)
  have hh : ∀ i, 0 < h i := by
    rintro (i | n)
    · exact hg i
    · exact sub_pos.mpr n.property.2
  have hin : (generated g hg).points ⊆ (generated h hh).points := by
    rintro x ⟨n,rfl⟩
    refine ⟨Sum.elim n (fun _ ↦ 0), ?_⟩
    simp [count, Fintype.sum_sum_type, h]
  have hshift (n : S) : count g n.val - r ∈ (generated h hh).points := by
    refine ⟨fun i ↦ if i = Sum.inr n then 1 else 0, ?_⟩
    simp [count, h, ite_mul]
  refine ⟨ι ⊕ S, inferInstance, h, hh, hin, ?_⟩
  rintro x ⟨n,rfl⟩ hr
  let m : ι → ℕ := fun i ↦ min (n i) (k i)
  have hm : r ≤ count g m := by
    by_cases hn : ∀ i, n i ≤ k i
    · have he : m = n := funext fun i ↦ min_eq_left (hn i)
      rwa [he]
    · push Not at hn
      obtain ⟨i,hi⟩ := hn
      have he : m i = k i := min_eq_right hi.le
      calc
        r ≤ (m i : ℝ) * g i := he ▸ (div_le_iff₀ (hg i)).mp (hk i).le
        _ ≤ count g m := Finset.single_le_sum
          (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hg j).le) (Finset.mem_univ i)
  have hm' : count g m - r ∈ (generated h hh).points := by
    rcases hm.eq_or_lt with he | hl
    · rw [← he, sub_self]; exact zero_mem_generated _ _
    · exact hshift ⟨m,fun i ↦ min_le_right _ _,hl⟩
  have hmn : n = m + (n - m) :=
    funext fun i ↦ (Nat.add_sub_of_le (min_le_left (n i) (k i))).symm
  rw [hmn, count_add, add_sub_right_comm]
  exact add_mem_generated hm' (hin ⟨n-m,rfl⟩)

end Dulac.Recovery.Grid
