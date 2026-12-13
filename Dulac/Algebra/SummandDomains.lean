module

public import Dulac.Algebra.Height
public import Dulac.Algebra.Slices

@[expose] public section

/-!
# Domains of summands and canonical cores (4.5)–(4.7)

The alternative in the domain condition is taken separately for each
weight. The cylinder inclusion has no converse in general.
-/

noncomputable section

open Filter Topology
open scoped NNReal

namespace Dulac.Algebra.Region

variable {n : ℕ} (A : Region n)

def margin (T : CPoint n) (i : Fin n) : ℝ :=
  height (A.core i).κ (T i) - (A.core i).L

def radial (k : Exponent n) (T : CPoint n) : ℝ :=
  ∑ i, (k i : ℝ) * A.margin T i

def logIndex (l : ℕ) : ℝ := Real.log ((l : ℝ) + 1)

theorem logIndex_nonneg (l : ℕ) : 0 ≤ logIndex l :=
  Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem logIndex_mono : Monotone logIndex :=
  fun _ _ h => Real.log_le_log (by positivity) (add_le_add_left (Nat.cast_le.mpr h) _)

def summand (l : ℕ) : Set (CPoint n) :=
  {T | T ∈ A.base ∧ ∀ k ∈ A.weights, angle k (im T) < A.θ ∨ logIndex l < A.radial k T}

def coreOrder (i : Fin n) : ℝ≥0 := A.weights.sup fun k => (k i)⁻¹

def deepCore (l : ℕ) (i : Fin n) : Recovery.Core where
  L := (A.core i).L + (A.coreOrder i : ℝ) * logIndex l
  κ := (A.core i).κ
  pos := (A.core i).pos
  lt := ((A.core i).lt).trans_le
    (le_add_of_nonneg_right (mul_nonneg (A.coreOrder i).property (logIndex_nonneg l)))

def productCore (l : ℕ) : Set (CPoint n) :=
  {T | ∀ i, T i ∈ (A.deepCore l i).domain}

theorem common_subset_summand (l : ℕ) : A.common ⊆ A.summand l :=
  fun _ hT => ⟨hT.1, fun k hk => Or.inl (hT.2 k hk)⟩

theorem summand_antitone : Antitone A.summand :=
  fun _ _ h _ hT => ⟨hT.1, fun k hk => (hT.2 k hk).imp_right ((logIndex_mono h).trans_lt ·)⟩

theorem deepCore_subset (l : ℕ) (i : Fin n) : (A.deepCore l i).domain ⊆ (A.core i).domain :=
  (A.core i).nested
    (le_add_of_nonneg_right (mul_nonneg (A.coreOrder i).property (logIndex_nonneg l))) le_rfl

theorem productCore_subset_base (l : ℕ) : A.productCore l ⊆ A.base :=
  fun _ h i => A.deepCore_subset l i (h i)

theorem margin_pos {T : CPoint n} (hT : T ∈ A.base) (i : Fin n) : 0 < A.margin T i :=
  sub_pos.mpr ((core_iff_height _ _).mp (hT i)).2

theorem continuousAt_margin {T : CPoint n} (hT : T ∈ A.base) (i : Fin n) :
    ContinuousAt (fun T => A.margin T i) T := by
  have ht := ((core_iff_height _ _).mp (hT i)).1
  exact ((continuousAt_height (A.core i).pos ht).comp (f := fun z : CPoint n => z i)
    (continuous_apply i).continuousAt).sub continuousAt_const

theorem continuousAt_radial {T : CPoint n} (hT : T ∈ A.base) (k : Exponent n) :
    ContinuousAt (A.radial k) T :=
  tendsto_finsetSum _ fun i _ => (A.continuousAt_margin hT i).const_mul (k i : ℝ)

theorem isOpen_summand (l : ℕ) : IsOpen (A.summand l) := by
  refine isOpen_iff_mem_nhds.mpr fun T hT => ?_
  have hb : ∀ᶠ z in 𝓝 T, z ∈ A.base := A.isOpen_base.mem_nhds hT.1
  refine hb.and ((eventually_all_finset A.weights).mpr fun k hk => ?_)
  rcases hT.2 k hk with ha | hr
  · exact (((continuous_angle k).comp continuous_im).continuousAt.eventually
      (gt_mem_nhds ha)).mono fun _ h => Or.inl h
  · exact ((A.continuousAt_radial hT.1 k).eventually
      (lt_mem_nhds hr)).mono fun _ h => Or.inr h

theorem isPathConnected_summand (l : ℕ) : IsPathConnected (A.summand l) := by
  refine pathConnected_of_smaller_im (fun i => (A.core i).L)
    (fun _ hz i => (hz.1 i).1) (fun _ hx => A.common_subset_summand l (A.real_mem hx)) ?_
  intro z hz w hr hi
  refine ⟨fun i => core_smaller_im _ (hz.1 i) (hr i) (hi i), fun k hk => ?_⟩
  rcases hz.2 k hk with ha | ha
  · exact Or.inl ((angle_mono k hi).trans_lt ha)
  · refine Or.inr (ha.trans_le (Finset.sum_le_sum fun i _ => ?_))
    refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) (k i).property
    exact (height_smaller_im (A.core i).pos ((core_iff_height _ _).mp (hz.1 i)).1
      (hr i) (hi i)).2

theorem deep_margin {T : CPoint n} {l : ℕ} {i : Fin n} (hi : T i ∈ (A.deepCore l i).domain) :
    (A.coreOrder i : ℝ) * logIndex l < A.margin T i := by
  have h := ((core_iff_height _ _).mp hi).2
  change (A.core i).L + _ < height (A.core i).κ (T i) at h
  unfold margin
  linarith

/-- A single deep coordinate with nonzero weight ensures the radial alternative. -/
theorem radial_of_deep {T : CPoint n} (hT : T ∈ A.base) {k : Exponent n} (hk : k ∈ A.weights)
    {l : ℕ} {i : Fin n} (hki : 0 < k i) (hi : T i ∈ (A.deepCore l i).domain) :
    logIndex l < A.radial k T := by
  have hpos : 0 < (k i : ℝ) := hki
  have hle : (k i)⁻¹ ≤ A.coreOrder i := Finset.le_sup (f := fun k => (k i)⁻¹) hk
  have hle' : (k i : ℝ)⁻¹ ≤ (A.coreOrder i : ℝ) := hle
  have he := (mul_le_mul_of_nonneg_right hle' (logIndex_nonneg l)).trans_lt (A.deep_margin hi)
  rw [inv_mul_lt_iff₀ hpos] at he
  exact he.trans_le (Finset.single_le_sum (fun j _ =>
    mul_nonneg (k j).property (A.margin_pos hT j).le) (Finset.mem_univ i))

theorem productCore_subset_summand (l : ℕ) : A.productCore l ⊆ A.summand l := by
  intro T hT
  have hbase := A.productCore_subset_base l hT
  refine ⟨hbase, fun k hk => ?_⟩
  by_cases he : ∃ i, 0 < k i
  · obtain ⟨i, hi⟩ := he
    exact Or.inr (A.radial_of_deep hbase hk hi (hT i))
  · have hzero : k = 0 := by
      funext i
      exact le_antisymm (le_of_not_gt fun hi => he ⟨i, hi⟩) zero_le
    exact Or.inl (by simpa [hzero, angle] using A.angle_pos)

@[simp] theorem summand_zero : A.summand 0 = A.base := by
  refine Set.Subset.antisymm (fun _ h => h.1) fun T hT => A.productCore_subset_summand 0 ?_
  simpa [productCore, deepCore, logIndex, base] using hT

theorem radial_init (A : Region (n + 1)) (k : Exponent (n + 1)) (T : CPoint (n + 1)) :
    A.radial k T = A.init.radial (Fin.init k) (Fin.init T) +
      (k (Fin.last n) : ℝ) * A.margin T (Fin.last n) := by
  simp only [radial, Fin.sum_univ_castSucc, margin, init, Fin.init]

theorem coreOrder_init (A : Region (n + 1)) (i : Fin n) :
    A.init.coreOrder i = A.coreOrder i.castSucc := by
  simp only [coreOrder, init, Finset.sup_image, Function.comp_def, Fin.init]

/-- Cylinder inclusion in (4.7) for the coordinate to be extracted. -/
theorem cylinder (A : Region (n + 1)) {l : ℕ} {T : CPoint (n + 1)}
    (ht : Fin.init T ∈ A.init.summand l) (hu : T (Fin.last n) ∈ (A.deepCore l (Fin.last n)).domain) :
    T ∈ A.summand l := by
  have hbase : T ∈ A.base := Fin.lastCases (A.deepCore_subset l (Fin.last n) hu) ht.1
  refine ⟨hbase, fun k hk => ?_⟩
  rcases eq_or_lt_of_le (show 0 ≤ k (Fin.last n) from zero_le) with he | hp
  · have h := ht.2 (Fin.init k) (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
    rw [angle_init, radial_init, ← he, NNReal.coe_zero, zero_mul, zero_mul, add_zero, add_zero]
    exact h
  · exact Or.inr (A.radial_of_deep hbase hk hp hu)

/-- Domain part of restriction of common data in §4.1. -/
structure Refines (B A : Region n) : Prop where
  L_le : ∀ i, (A.core i).L ≤ (B.core i).L
  κ_le : ∀ i, (A.core i).κ ≤ (B.core i).κ
  weights_sub : A.weights ⊆ B.weights
  angle_le : B.θ ≤ A.θ

namespace Refines

variable {A B : Region n} (h : Refines B A)
include h

theorem base_subset : B.base ⊆ A.base :=
  fun _ hT i => (A.core i).nested (h.L_le i) (h.κ_le i) (hT i)

theorem common_subset : B.common ⊆ A.common :=
  fun _ hT => ⟨h.base_subset hT.1, fun k hk => (hT.2 k (h.weights_sub hk)).trans_le h.angle_le⟩

theorem radial_le {T : CPoint n} (hT : T ∈ B.base) (k : Exponent n) :
    B.radial k T ≤ A.radial k T := by
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (k i).property
  exact sub_le_sub ((height_antitone (A.core i).pos (h.κ_le i)
    ((core_iff_height _ _).mp (hT i)).1).2) (h.L_le i)

theorem summand_subset (l : ℕ) : B.summand l ⊆ A.summand l :=
  fun _ hT => ⟨h.base_subset hT.1, fun k hk =>
    (hT.2 k (h.weights_sub hk)).imp (·.trans_le h.angle_le) (·.trans_le (h.radial_le hT.1 k))⟩

theorem coreOrder_le (i : Fin n) : A.coreOrder i ≤ B.coreOrder i :=
  Finset.sup_le fun _ hk => Finset.le_sup (f := fun k => (k i)⁻¹) (h.weights_sub hk)

theorem productCore_subset (l : ℕ) : B.productCore l ⊆ A.productCore l := by
  intro T hT i
  refine (A.deepCore l i).nested (d' := B.deepCore l i) ?_ (h.κ_le i) (hT i)
  exact add_le_add (h.L_le i)
    (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (h.coreOrder_le i)) (logIndex_nonneg l))

end Refines
end Dulac.Algebra.Region
