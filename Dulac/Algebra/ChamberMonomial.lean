module

public import Dulac.Algebra.Monomial
public import Dulac.Algebra.Chamber

@[expose] public section

/-!
# Monomial substitutions preserve the direction chamber

In particular the direction of a source representative is `M d`, retaining
the chosen analytic determination through the substitution.
-/

noncomputable section

open Filter Topology
open scoped NNReal

namespace Dulac.Algebra

variable {m n : ℕ}

theorem exists_mapsGrid (M : Rows m n) (G : Grids m) (hG : ∀ i, Generated (G i)) :
    ∃ H : Grids n, (∀ j, Generated (H j)) ∧ MapsGrid M G H := by
  choose H hH hs using fun j => Recovery.Grid.FG.linearCombination G hG
    (fun i => (M i j : ℝ)) (fun i => (M i j).property)
  refine ⟨H, hH, fun α j => ?_⟩
  have h := hs j (fun i => (α.val i : ℝ)) α.property
  simpa only [transfer, NNReal.coe_sum, NNReal.coe_mul, mul_comm] using h

namespace Region

theorem targetWeights_congr (M : Rows m n) {A B : Region m} (h : A.weights = B.weights) :
    A.targetWeights M = B.targetWeights M := by
  have he : A.coreOrder = B.coreOrder := by funext i; simp only [coreOrder, h]
  simp only [targetWeights, active, h, he]

theorem targetκ_congr (M : Rows m n) {A B : Region m} (h : ∀ i, (A.core i).κ = (B.core i).κ) :
    A.targetκ M = B.targetκ M := by
  unfold targetκ
  have he : (fun i => (⟨(A.core i).κ, (A.core i).pos.le⟩ : ℝ≥0)) =
      (fun i => (⟨(B.core i).κ, (B.core i).pos.le⟩ : ℝ≥0)) :=
    funext fun i => Subtype.ext (h i)
  rw [he]

end Region

/-- Every finite set of weights admits a sufficiently small cube. -/
theorem exists_direction_size (W : Finset (Exponent n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ ∀ k ∈ W, η * ∑ i, (k i : ℝ) ≤ Real.pi / 2 := by
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ k ∈ W, t * ∑ i, (k i : ℝ) ≤ Real.pi / 2 := by
    refine (eventually_all_finset W).mpr fun k _ => ?_
    have ht : Tendsto (fun t : ℝ => t * ∑ i, (k i : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using hid.mul_const (∑ i, (k i : ℝ))
    exact ht.eventually (ge_mem_nhds (half_pos Real.pi_pos))
  obtain ⟨η, hη, hw⟩ := (h.and (Ioo_mem_nhdsGT hε)).exists
  exact ⟨η, hw.1, hw.2.le, hη⟩

/-- (C4) on positive-orthant germs. No rank or surjectivity assumption on
the substitution matrix is needed. -/
theorem InChamber.monomial {f : Point m → ℂ} (hf : InChamber f) (M : Rows m n)
    (hM : ∀ i, ∃ j, 0 < M i j) {c : Point m} (hc : ∀ i, 0 < c i) :
    InChamber (f ∘ mapInput M c) := by
  obtain ⟨D, hD⟩ := hf
  obtain ⟨H, hH, hg⟩ := exists_mapsGrid M D.grids D.generated
  obtain ⟨A, r, p, hA, _⟩ := hD D.center D.center_mem
  have he : ∀ᶠ d in orthant n, mapDir M d ∈ box m D.ε :=
    (tendsto_mapDir M hM).eventually <| eventually_orthant.mpr ⟨_, D.ε_pos, fun _ h => h⟩
  obtain ⟨ε, hε, he⟩ := eventually_orthant.mp he
  obtain ⟨η, hη, hle, hsize⟩ := exists_direction_size (A.targetWeights M) hε
  let E : ChamberData n :=
    ⟨H, hH, A.targetWeights M, fun _ => A.targetκ M, fun _ => A.targetκ_pos M, η, hη, hsize⟩
  refine ⟨E, fun d hd => ?_⟩
  have hx := he d (box_mono hle hd)
  obtain ⟨B, s, q, hB, heq⟩ := hD (mapDir M d) hx
  refine ⟨B.target M (shift c), s, q.monomial M hM (shift c) hg, ?_, ?_⟩
  · exact ⟨Region.targetWeights_congr M (hB.1.trans hA.1.symm),
      fun _ => Region.targetκ_congr M (fun i => (hB.2 i).trans (hA.2 i).symm)⟩
  · filter_upwards [eventually_pos _, (tendsto_mapInput M hM hc).eventually heq] with x hp hv
    change q.value (pull M (shift c) (Region.coords d x)) = f (mapInput M c x)
    rw [pull_coords M hc d hp]
    exact hv

end Dulac.Algebra
