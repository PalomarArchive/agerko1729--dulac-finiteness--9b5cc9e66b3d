module

public import Dulac.Algebra.ChamberMonomial

@[expose] public section

/-!
# Common data and restriction

The summand and core inclusions in §4.1 give contractive restrictions.
The new weights, winding parameters and generators for two chamber
germs are independent of the direction.
-/

noncomputable section

open Filter Topology
open scoped NNReal

namespace Dulac.Algebra

variable {n : ℕ}

def GridSubset (G H : Grids n) : Prop := ∀ i, (G i).points ⊆ (H i).points

def PowerMap.identity {G H : Grids n} (h : GridSubset G H) : PowerMap G H where
  map := id
  analytic _ := analyticAt_id
  expo α := ⟨α.val, fun i => h i (α.property i)⟩
  scale _ := 1
  action _ _ := (one_mul _).symm

namespace Region

theorem productCore_antitone (A : Region n) : Antitone A.productCore := by
  intro l k hl T hT i
  refine (A.deepCore l i).nested (d' := A.deepCore k i) ?_ le_rfl (hT i)
  exact add_le_add_right (mul_le_mul_of_nonneg_left (logIndex_mono hl) (A.coreOrder i).property) _

def join (A B : Region n) : Region n where
  core i :=
    { L := max (A.core i).L (B.core i).L
      κ := max (A.core i).κ (B.core i).κ
      pos := (A.core i).pos.trans_le (le_max_left _ _)
      lt := max_lt_max (A.core i).lt (B.core i).lt }
  weights := A.weights ∪ B.weights
  θ := min A.θ B.θ
  angle_pos := lt_min A.angle_pos B.angle_pos

theorem join_left (A B : Region n) : Refines (A.join B) A :=
  ⟨fun _ => le_max_left _ _, fun _ => le_max_left _ _, Finset.subset_union_left, min_le_left _ _⟩

theorem join_right (A B : Region n) : Refines (A.join B) B :=
  ⟨fun _ => le_max_right _ _, fun _ => le_max_right _ _, Finset.subset_union_right, min_le_right _ _⟩

end Region

namespace Family

variable {A B : Region n} {G H : Grids n} {r s : ℝ} (p : Family A G r)

def withRate (hs : 1 < s) (hle : s ≤ r) : Family A G s where
  wide := p.wide
  grows := hs
  term := p.term
  summable := Summable.of_nonneg_of_le
    (fun l => mul_nonneg (pow_nonneg (zero_lt_one.trans hs).le l) (p.bound_nonneg l))
    (fun l => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_lt_one.trans hs).le hle l)
      (p.bound_nonneg l)) p.summable

theorem cost_withRate (hs : 1 < s) (hle : s ≤ r) : (p.withRate hs hle).cost ≤ p.cost :=
  (p.withRate hs hle).summable.tsum_le_tsum (fun l =>
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_lt_one.trans hs).le hle l)
      (p.bound_nonneg l)) p.summable

variable (hB : Region.Refines B A) (hθ : Real.pi / 2 < B.θ) (hG : GridSubset G H)
  (hs : 1 < s) (hle : s ≤ r)

def restrict : Family B H s :=
  (PowerMap.identity hG).onFamily (p.withRate hs hle) hθ hB.summand_subset hB.productCore_subset

theorem value_restrict : (p.restrict hB hθ hG hs hle).value = p.value := rfl

theorem cost_restrict : (p.restrict hB hθ hG hs hle).cost ≤ p.cost :=
  p.cost_withRate hs hle

end Family

namespace ChamberData

/-- Two representatives on exactly the same data, at every direction of one cube. -/
def Represents₂ (D : ChamberData n) (f g : Point n → ℂ) : Prop :=
  ∀ d ∈ box n D.ε, ∃ (A : Region n) (r : ℝ) (p q : Family A D.grids r),
    D.Matches A ∧ Region.values d p.value =ᶠ[orthant n] f ∧ Region.values d q.value =ᶠ[orthant n] g

theorem common {D E : ChamberData n} {f g : Point n → ℂ}
    (hf : D.Represents f) (hg : E.Represents g) :
    ∃ J : ChamberData n, J.Represents₂ f g := by
  choose H hH hD hE using fun i => Recovery.Grid.FG.merge (D.generated i) (E.generated i)
  let W := D.weights ∪ E.weights
  obtain ⟨η, hη, hl, ha⟩ := exists_direction_size W (lt_min D.ε_pos E.ε_pos)
  let J : ChamberData n := ⟨H, hH, W, fun i => max (D.κ i) (E.κ i),
    fun i => (D.κ_pos i).trans_le (le_max_left _ _), η, hη, ha⟩
  refine ⟨J, fun d hd => ?_⟩
  obtain ⟨A, r, p, hA, hp⟩ := hf d (box_mono (hl.trans (min_le_left _ _)) hd)
  obtain ⟨B, s, q, hB, hq⟩ := hg d (box_mono (hl.trans (min_le_right _ _)) hd)
  have hw : Real.pi / 2 < (A.join B).θ := lt_min p.wide q.wide
  have hr : 1 < min r s := lt_min p.grows q.grows
  refine ⟨A.join B, min r s,
    p.restrict (A.join_left B) hw hD hr (min_le_left _ _),
    q.restrict (A.join_right B) hw hE hr (min_le_right _ _), ?_, hp, hq⟩
  exact ⟨congrArg₂ (· ∪ ·) hA.1 hB.1, fun i => congrArg₂ max (hA.2 i) (hB.2 i)⟩

end ChamberData

theorem InChamber.common {f g : Point n → ℂ} (hf : InChamber f) (hg : InChamber g) :
    ∃ D : ChamberData n, D.Represents₂ f g :=
  ChamberData.common hf.choose_spec hg.choose_spec

end Dulac.Algebra
