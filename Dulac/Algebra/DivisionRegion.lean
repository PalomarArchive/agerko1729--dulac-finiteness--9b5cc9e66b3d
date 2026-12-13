module

public import Dulac.Algebra.CoreDivision

@[expose] public section

/-!
# Target domain for last-coordinate division

Face weights with the last entry set to zero guarantee that the other
coordinates on a summand domain lie in the projected summand domain.
The direct estimate `uniform_tail` permits keeping the original core
orders. The new winding parameter depends only on the original one
and the two exponents.
-/

noncomputable section

open scoped NNReal

namespace Dulac.Algebra

open Recovery

variable {n : ℕ} {b : ℝ} {r : ℝ≥0}

def divCore (q : Core) (h : (r : ℝ) < b) : Core :=
  let κ := q.κ * b / (b - r)
  { L := q.L + κ
    κ := κ
    pos := div_pos (mul_pos q.pos (r.property.trans_lt h)) (sub_pos.mpr h)
    lt := lt_add_of_pos_left _ q.Lpos }

theorem divCore_gap (q : Core) (h : (r : ℝ) < b) : Gap q (divCore q h) b r :=
  ⟨r.property, h, le_add_of_nonneg_right (divCore q h).pos.le,
    (div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')).ge⟩

theorem divCore_κ_le (q : Core) (h : (r : ℝ) < b) : q.κ ≤ (divCore q h).κ :=
  (le_div_iff₀ (sub_pos.mpr h)).mpr (mul_le_mul_of_nonneg_left (sub_le_self _ r.property) q.pos.le)

namespace Region

variable (A : Region (n + 1))

def face (k : Exponent (n + 1)) : Exponent (n + 1) := Fin.snoc (Fin.init k) 0

def divisionWeights (W : Finset (Exponent (n + 1))) : Finset (Exponent (n + 1)) :=
  W ∪ W.image face

def division (h : (r : ℝ) < b) : Region (n + 1) :=
  { A with
    weights := divisionWeights A.weights
    core := Fin.snoc (Fin.init A.core) (divCore (A.core (Fin.last n)) h) }

variable (h : (r : ℝ) < b)

@[simp] theorem division_last : (A.division h).core (Fin.last n) = divCore (A.core (Fin.last n)) h :=
  by simp [division]

@[simp] theorem division_cast (j : Fin n) : (A.division h).core j.castSucc = A.core j.castSucc :=
  by simp [division, Fin.init]

theorem division_refines : Refines (A.division h) A := by
  refine ⟨?_, ?_, Finset.subset_union_left, le_rfl⟩
  · intro i
    induction i using Fin.lastCases with
    | last => rw [division_last]; exact (divCore_gap _ h).baseline
    | cast i => rw [division_cast]
  · intro i
    induction i using Fin.lastCases with
    | last => rw [division_last]; exact divCore_κ_le _ h
    | cast i => rw [division_cast]

theorem div_gap : Gap (A.core (Fin.last n)) ((A.division h).core (Fin.last n)) b r := by
  rw [division_last]
  exact divCore_gap _ h

theorem deep_gap (l : ℕ) :
    Gap ((A.deep l).core (Fin.last n)) (((A.division h).deep l).core (Fin.last n)) b r := by
  have hh := A.div_gap h
  refine ⟨hh.nonneg, h, ?_, hh.angle⟩
  exact add_le_add hh.baseline (mul_le_mul_of_nonneg_right
    (NNReal.coe_le_coe.mpr ((A.division_refines h).coreOrder_le _)) (logIndex_nonneg _))

theorem division_init_summand {l : ℕ} {T : CPoint (n + 1)}
    (hT : T ∈ (A.division h).summand l) : Fin.init T ∈ A.init.summand l := by
  refine ⟨fun i => (A.division_refines h).base_subset hT.1 i.castSucc, fun k hk => ?_⟩
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
  have hf : face q ∈ (A.division h).weights :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  have ha := hT.2 (face q) hf
  rw [angle_init, radial_init] at ha
  simp only [face, Fin.snoc_last, Fin.init_snoc, NNReal.coe_zero, zero_mul, add_zero] at ha
  have he : (A.division h).init.core = A.init.core := funext fun j => A.division_cast h j
  simp only [radial, margin, he] at ha
  exact ha

theorem division_admissible {d : Point (n + 1)} (hd : A.admissible d) :
    (A.division h).admissible d := by
  intro k hk
  rcases Finset.mem_union.mp hk with hk | hk
  · exact hd k hk
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    rw [angle_init]
    simp only [face, Fin.init_snoc, Fin.snoc_last, NNReal.coe_zero, zero_mul, add_zero]
    exact admissible_init hd (Fin.init j) (Finset.mem_image.mpr ⟨j, hj, rfl⟩)

end Region

theorem exists_shiftGrid (G : Grids (n + 1)) (hg : ∀ i, Generated (G i)) (r : ℝ≥0) :
    ∃ H : Grids (n + 1), (∀ i, Generated (H i)) ∧
      GridSubset G H ∧ ProductSer.ShiftGrid G H r := by
  obtain ⟨K, hK, hk, hs⟩ := (hg (Fin.last n)).shift r
  let H : Grids (n + 1) := Fin.snoc (Fin.init G) K
  refine ⟨H, ?_, ?_, ?_⟩
  · intro i
    induction i using Fin.lastCases with
    | last => simpa [H] using hK
    | cast j => simpa [H, Fin.init] using hg j.castSucc
  · intro i
    induction i using Fin.lastCases with
    | last => simpa [H] using hk
    | cast j => simp [H, Fin.init]
  · intro α ha i
    induction i using Fin.lastCases with
    | last =>
      simpa [H, ProductSer.lower, NNReal.coe_sub ha] using hs _ (α.property (Fin.last n)) ha
    | cast j => simpa [H, ProductSer.lower, Fin.init] using α.property j.castSucc

end Dulac.Algebra
