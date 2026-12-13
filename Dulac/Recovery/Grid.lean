module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Exponent sets

Scalar recovery uses local finiteness and nonnegativity. The grids generated
by a finite list of positive real numbers in (3.3) satisfy both properties.
-/

noncomputable section

open Set

namespace Dulac.Recovery

structure Grid where
  points : Set ℝ
  nonneg : ∀ a ∈ points, 0 ≤ a
  finite : ∀ b, (points ∩ Iic b).Finite

namespace Grid

/-- Exponents strictly below a cutoff. -/
def low (G : Grid) (b : ℝ) : Finset ℝ :=
  ((G.finite b).toFinset).filter (· < b)

@[simp] lemma mem_low {G : Grid} {a b : ℝ} : a ∈ G.low b ↔ a ∈ G.points ∧ a < b := by
  simp only [low, Finset.mem_filter, Set.Finite.mem_toFinset, mem_inter_iff, mem_Iic]
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.le⟩, h.2⟩⟩

variable {ι : Type*} [Fintype ι]

/-- Evaluate a count vector. The image, rather than the count space, is
the indexing set for the coefficients. -/
def count (g : ι → ℝ) (n : ι → ℕ) : ℝ := ∑ i, n i * g i

lemma count_nonneg (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i) (n : ι → ℕ) :
    0 ≤ count g n :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hg i)

lemma count_add (g : ι → ℝ) (n m : ι → ℕ) :
    count g (n + m) = count g n + count g m := by
  simp [count, add_mul, Finset.sum_add_distrib]

lemma finite_counts (g : ι → ℝ) (hg : ∀ i, 0 < g i) (b : ℝ) :
    {n : ι → ℕ | count g n ≤ b}.Finite := by
  choose k hk using fun i ↦ exists_nat_gt (b / g i)
  refine (Set.Finite.pi' (fun i ↦ Set.finite_Iic (k i))).subset ?_
  intro n hn i
  have hb : (n i : ℝ) * g i ≤ count g n :=
    Finset.single_le_sum (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hg j).le)
      (Finset.mem_univ i)
  exact Nat.cast_le.mp (((le_div_iff₀ (hg i)).mpr (hb.trans hn)).trans (hk i).le)

/-- (3.3), including the zero grid when the generator type is empty. -/
def generated (g : ι → ℝ) (hg : ∀ i, 0 < g i) : Grid where
  points := Set.range (count g)
  nonneg := by
    rintro _ ⟨n, rfl⟩
    exact count_nonneg g (fun i ↦ (hg i).le) n
  finite b := by
    refine ((finite_counts g hg b).image (count g)).subset ?_
    rintro _ ⟨⟨n, rfl⟩, hn⟩
    exact ⟨n, hn, rfl⟩

lemma zero_mem_generated (g : ι → ℝ) (hg : ∀ i, 0 < g i) :
    0 ∈ (generated g hg).points := ⟨0, by simp [count]⟩

lemma add_mem_generated {g : ι → ℝ} {hg : ∀ i, 0 < g i} {a b : ℝ}
    (ha : a ∈ (generated g hg).points) (hb : b ∈ (generated g hg).points) :
    a + b ∈ (generated g hg).points := by
  obtain ⟨n, rfl⟩ := ha
  obtain ⟨m, rfl⟩ := hb
  exact ⟨_, count_add _ _ _⟩

end Grid
end Dulac.Recovery
