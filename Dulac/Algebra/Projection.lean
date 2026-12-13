module

public import Dulac.Algebra.UniformTail

@[expose] public section

/-!
# Domain parameters for extraction and scalar recovery

An auxiliary zero order in `scalarWeights` has no effect on either
the common domain or the summand domains.
-/

noncomputable section

open scoped NNReal

namespace Dulac.Algebra.Region

open Recovery

variable {n : ℕ} (A : Region n)

def deep (l : ℕ) : Region n := { A with core := A.deepCore l }

@[simp] theorem deep_base (l : ℕ) : (A.deep l).base = A.productCore l := rfl

def scalarWeights (i : Fin n) (hθ : Real.pi / 2 < A.θ) (r : ℝ) (hr : 1 < r) : Weights where
  base := A.core i
  orders := insert 0 (A.weights.image fun k => (k i)⁻¹)
  nonempty := Finset.insert_nonempty ..
  angle := A.θ
  wide := hθ
  rate := r
  grows := hr

theorem scalar_order (i : Fin n) (hθ : Real.pi / 2 < A.θ) (r : ℝ) (hr : 1 < r) :
    (A.scalarWeights i hθ r hr).order = A.coreOrder i := by
  apply le_antisymm
  · refine Finset.max'_le _ _ _ fun ω hω => ?_
    rcases Finset.mem_insert.mp hω with rfl | he
    · exact zero_le
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
      exact Finset.le_sup (f := fun k => (k i)⁻¹) hk
  · refine Finset.sup_le fun k hk => Finset.le_max' _ _ ?_
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, hk, rfl⟩)

theorem scalar_core (i : Fin n) (hθ : Real.pi / 2 < A.θ) (r : ℝ) (hr : 1 < r) (l : ℕ) :
    (A.scalarWeights i hθ r hr).core l = A.deepCore l i := by
  unfold Weights.core
  rw [scalar_order]
  rfl

theorem exp_cost (i : Fin n) (hθ : Real.pi / 2 < A.θ) {r : ℝ} (hr : 1 < r)
    {b : ℝ} (hb : 0 ≤ b) :
    ∃ D : ℝ, 0 < D ∧ ∀ l, Real.exp (b * (A.deepCore l i).L) ≤ D * r ^ l := by
  obtain ⟨D, hd, hD⟩ := (A.scalarWeights i hθ r hr).exp_cost hb
  refine ⟨D, hd, fun l => ?_⟩
  rw [← A.scalar_core i hθ r hr l]
  exact hD l

variable (A : Region (n + 1))

theorem deep_init (l : ℕ) : (A.deep l).init = A.init.deep l := by
  have h : Fin.init (A.deepCore l) = A.init.deepCore l := by
    funext i
    simp only [Fin.init, deepCore, coreOrder_init]
    rfl
  unfold deep init
  congr 1

theorem extraction_domain (l : ℕ) :
    Piece.Cylinder (A.deep l) (A.summand l) (A.init.summand l) := by
  refine ⟨?_, A.init.isOpen_summand l, (A.init.isPathConnected_summand l).isConnected.isPreconnected,
    fun x hx t ht => A.cylinder ?_ ?_⟩
  · rw [deep_init, deep_base]
    exact A.init.productCore_subset_summand l
  · rwa [Fin.init_snoc]
  · rw [Fin.snoc_last]
    exact ht

/-- Inclusion (4.25) with the other variables on the centred ray. -/
theorem scalar_fibre {x : Point n} (hx : x ∈ A.init.ray)
    (hθ : Real.pi / 2 < A.θ) (r : ℝ) (hr : 1 < r) {l : ℕ} {t : ℂ}
    (ht : t ∈ (A.scalarWeights (Fin.last n) hθ r hr).dom l) :
    Fin.snoc (ofR x) t ∈ A.summand l := by
  let i := Fin.last n
  let w := A.scalarWeights i hθ r hr
  let T : CPoint (n + 1) := Fin.snoc (ofR x) t
  have hbase : T ∈ A.base := by
    intro j
    induction j using Fin.lastCases with
    | last => simpa [T, scalarWeights] using ht.1
    | cast j => simpa [T, init, Fin.init] using (A.init.real_mem hx).1 j
  refine ⟨hbase, fun k hk => ?_⟩
  have ha : angle k (im T) = (k i : ℝ) * |t.im| := by
    simp [angle, im, T, ofR, Fin.sum_univ_castSucc, i]
  change angle k (im T) < A.θ ∨ logIndex l < A.radial k T
  rw [ha]
  rcases eq_or_lt_of_le (show 0 ≤ k i from zero_le) with he | hp
  · exact Or.inl (by simpa [← he] using A.angle_pos)
  have hp' : 0 < (k i : ℝ) := hp
  have hi : (k i)⁻¹ ∈ w.orders :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
  rcases ht.2 _ hi with h | h
  · change |t.im| < A.θ * ((k i)⁻¹ : ℝ≥0) at h
    rw [NNReal.coe_inv, lt_mul_inv_iff₀ hp', mul_comm] at h
    exact Or.inl h
  · have hh := ((core_iff_height _ _).mp h).2
    change (A.core i).L + ((k i)⁻¹ : ℝ≥0) * logIndex l < height (A.core i).κ t at hh
    have hval : T i = t := Fin.snoc_last _ _
    rw [← hval, NNReal.coe_inv] at hh
    have hle : (k i : ℝ)⁻¹ * logIndex l < A.margin T i := by
      unfold margin
      linarith
    rw [inv_mul_lt_iff₀ hp'] at hle
    exact Or.inr (hle.trans_le (Finset.single_le_sum (fun j _ =>
      mul_nonneg (k j).property (A.margin_pos hbase j).le) (Finset.mem_univ _)))

end Dulac.Algebra.Region
