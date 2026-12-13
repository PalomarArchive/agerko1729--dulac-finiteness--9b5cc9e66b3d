module

public import Dulac.Algebra.Transport

@[expose] public section

/-!
# Domain transport under monomial substitutions

For a row matrix with nonnegative entries, the logarithmic change of
coordinates (4.30) has the form `M T + b` with a real translation
`b = -log c`. This file proves the simultaneous inclusions of the domains
and the cores required in Proposition 4.9.
-/

noncomputable section

open scoped NNReal

namespace Dulac.Algebra

variable {m n : ℕ}

abbrev Rows (m n : ℕ) := Fin m → Exponent n

def transfer (M : Rows m n) (k : Exponent m) : Exponent n :=
  fun j => ∑ i, k i * M i j

def pull (M : Rows m n) (b : Point m) (T : CPoint n) : CPoint m :=
  fun i => linearSum (M i) T + (b i : ℂ)

theorem mass_transfer (M : Rows m n) (k : Exponent m) (t : Point n) :
    mass (transfer M k) t = mass k (fun i => mass (M i) t) := by
  unfold mass transfer
  simp only [NNReal.coe_sum, NNReal.coe_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem mass_sub (k : Exponent n) (t u : Point n) :
    mass k (fun i => t i - u i) = mass k t - mass k u := by
  simp [mass, mul_sub, Finset.sum_sub_distrib]

theorem mass_mul (k : Exponent n) (t : Point n) (u : ℝ) :
    mass k (fun i => t i * u) = mass k t * u := by
  simp [mass, Finset.sum_mul, mul_assoc]

theorem abs_mass_le (k : Exponent n) (t : Point n) :
    |mass k t| ≤ mass k (fun i => |t i|) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]

theorem angle_pull_le (M : Rows m n) (k : Exponent m) (b : Point m) (T : CPoint n) :
    Region.angle k (im (pull M b T)) ≤ Region.angle (transfer M k) (im T) := by
  change mass k _ ≤ mass (transfer M k) (fun j => |im T j|)
  rw [mass_transfer]
  refine mass_mono _ fun i => ?_
  simpa only [im, pull, Complex.add_im, Complex.ofReal_im, add_zero, linearSum_im]
    using abs_mass_le (M i) (im T)

/-- Structural and size conditions of (4.28)–(4.32). The core-order
condition is independent of the angular and level estimates. -/
structure Compatible (A : Region m) (B : Region n) (M : Rows m n) (b : Point m) : Prop where
  row : ∀ i, ∃ j, 0 < M i j
  κ_le : ∀ i j, 0 < M i j → (A.core i).κ ≤ (M i j : ℝ) * (B.core j).κ
  size : ∀ i, threshold (A.core i).κ |b i| ≤ mass (M i) B.boundaries
  L_le : ∀ i, (A.core i).L + |b i| + 1 ≤ mass (M i) B.boundaries
  weights : ∀ k ∈ A.weights, transfer M k ∈ B.weights
  θ_le : B.θ ≤ A.θ
  order : ∀ i, (A.coreOrder i : ℝ) ≤ mass (M i) (fun j => (B.coreOrder j : ℝ))

namespace Compatible

variable {A : Region m} {B : Region n} {M : Rows m n} {b : Point m}
variable (h : Compatible A B M b) {T : CPoint n}
include h

theorem height_margin (hT : T ∈ B.base) (i : Fin m) :
    pull M b T i ∈ rightRegion (A.core i).κ ∧
      mass (M i) (B.margin T) < A.margin (pull M b T) i := by
  obtain ⟨hr, hs⟩ := transport_height (M i) (h.row i) (A.core i).pos B (h.κ_le i)
    (h.size i) hT (e := (b i : ℂ)) (by simp [Real.norm_eq_abs])
  refine ⟨hr, ?_⟩
  change mass (M i) (fun j => B.heights T j - B.boundaries j) <
    height (A.core i).κ (linearSum (M i) T + (b i : ℂ)) - (A.core i).L
  rw [mass_sub]
  linarith [h.L_le i]

theorem base : Set.MapsTo (pull M b) B.base A.base := by
  intro T hT i
  obtain ⟨hr, hs⟩ := h.height_margin hT i
  have hz : 0 ≤ mass (M i) (B.margin T) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (M i j).property (B.margin_pos hT j).le
  exact (core_iff_height _ _).mpr ⟨hr, sub_pos.mp (hz.trans_lt hs)⟩

theorem radial (hT : T ∈ B.base) (k : Exponent m) :
    B.radial (transfer M k) T ≤ A.radial k (pull M b T) := by
  change mass (transfer M k) _ ≤ mass k _
  rw [mass_transfer]
  exact mass_mono k (fun i => (h.height_margin hT i).2.le)

theorem common : Set.MapsTo (pull M b) B.common A.common := by
  intro T hT
  exact ⟨h.base hT.1, fun k hk =>
    ((angle_pull_le M k b T).trans_lt (hT.2 _ (h.weights k hk))).trans_le h.θ_le⟩

theorem summand (l : ℕ) : Set.MapsTo (pull M b) (B.summand l) (A.summand l) := by
  intro T hT
  refine ⟨h.base hT.1, fun k hk => ?_⟩
  rcases hT.2 _ (h.weights k hk) with ha | hr
  · exact Or.inl (((angle_pull_le M k b T).trans_lt ha).trans_le h.θ_le)
  · exact Or.inr (hr.trans_le (h.radial hT.1 k))

theorem productCore (l : ℕ) : Set.MapsTo (pull M b) (B.productCore l) (A.productCore l) := by
  intro T hT i
  obtain ⟨hr, hs⟩ := h.height_margin (B.productCore_subset_base l hT) i
  have he := mass_mono (M i) (fun j => (B.deep_margin (hT j)).le)
  rw [mass_mul] at he
  have h₁ := mul_le_mul_of_nonneg_right (h.order i) (Region.logIndex_nonneg l)
  have h₂ := h₁.trans_lt (he.trans_lt hs)
  refine (core_iff_height _ _).mpr ⟨hr, ?_⟩
  change (A.core i).L + _ < height (A.core i).κ (pull M b T i)
  unfold Region.margin at h₂
  linarith

end Compatible
end Dulac.Algebra
