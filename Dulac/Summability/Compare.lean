module

public import Dulac.Summability.Family

@[expose] public section

/-! # Nesting of directional wedges -/

namespace Dulac.Summability.Domain

theorem common_subset {A B : Domain} (hk : A.k = B.k) (ha : B.a ≤ A.a) (hL : B.L ≤ A.L) :
    A.common ⊆ B.common := by
  intro x hx
  have he : A.coord x = B.coord x := by rw [Domain.coord, Domain.coord, hk]
  rcases hx with hx | hx
  · rw [he] at hx
    by_cases h : 0 ≤ (B.coord x).im
    · left
      exact (hL.trans_lt hx).trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_right ha h) _)
    · right
      exact (hL.trans_lt hx).trans_le (sub_le_sub_left (mul_le_mul_of_nonpos_right A.small.le (le_of_not_ge h)) _)
  · exact Or.inr (hL.trans_lt (he ▸ hx))

end Dulac.Summability.Domain
