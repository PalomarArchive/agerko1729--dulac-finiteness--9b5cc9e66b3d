module

public import Dulac.Scales.Shear

@[expose] public section

/-! # One shear clears a lower bound from a whole grid -/

namespace Dulac.Scales

open Dulac.Algebra
open scoped NNReal

noncomputable section

variable {n : ℕ}

def allowance (b w : Exponent n) (j : Fin n) := ∑ i, if i < j then b i * w i else 0

def weights (b d : Exponent n) (j : Fin n) : ℝ≥0 :=
  1 + (∑ i, if _ : i < j then b i * weights b d i else 0) / d j
termination_by j.val

theorem weights_eq (b d : Exponent n) (j : Fin n) :
    weights b d j = 1 + allowance b (weights b d) j / d j := by rw [weights]; rfl

theorem weights_one (b d : Exponent n) (j : Fin n) : 1 ≤ weights b d j := by
  rw [weights_eq]
  exact le_self_add

theorem weights_large (b d : Exponent n) (j : Fin n) (hd : d j ≠ 0) :
    allowance b (weights b d) j ≤ d j * weights b d j := by
  rw [weights_eq,mul_add,mul_div_cancel₀ _ hd]
  exact le_add_self

theorem row_le (w : Exponent n) (i k : Fin n) (h : 1 ≤ w i) : row w i k ≤ w i := by
  unfold row
  split_ifs <;> first | rfl | exact h | exact zero_le

/-- Only the lower point of comparison needs a bound. Arbitrarily large
exponents in the slower coordinates of the upper point are harmless. -/
theorem weight_compare (a b d : Exponent n) (hd : ∀ i, 0 < d i)
    (hg : ∀ i, b i < a i → b i + d i ≤ a i) (hab : toColex b ≤ toColex a) :
    transfer (row (weights b d)) b ≤ transfer (row (weights b d)) a := by
  rcases hab.eq_or_lt with he | ⟨j,he,hp⟩
  · rw [toColex.injective he]
  change ∀ i, j < i → b i = a i at he
  change b j < a j at hp
  let w := weights b d
  intro k
  change (∑ i, b i * row w i k) ≤ ∑ i, a i * row w i k
  by_cases hk : k < j
  · have h (i : Fin n) :
        b i * row w i k + (if i = j then allowance b w j else 0) ≤
          a i * row w i k + (if i < j then b i * w i else 0) := by
      rcases lt_trichotomy i j with hh | hh | hh
      · simp only [ite_eq_right hh.ne, ite_eq_left hh, add_zero]
        exact (mul_le_mul_of_nonneg_left (row_le w i k (weights_one _ _ _)) zero_le).trans le_add_self
      · subst i
        simp only [lt_self_iff_false,ite_false,add_zero,row,ite_eq_left hk]
        calc
          _ ≤ b j * w j + d j * w j := add_le_add le_rfl (weights_large b d j (hd j).ne')
          _ ≤ a j * w j := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (hg j hp) zero_le
      · simp [hh.ne',hh.not_gt,he i hh]
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
    simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hsum
    exact le_of_add_le_add_right hsum
  · refine Finset.sum_le_sum fun i _ => ?_
    rcases lt_trichotomy i j with hh | hh | hh
    · have hik := hh.trans_le (le_of_not_gt hk)
      simp [row,hik.not_gt,hik.ne]
    · subst i
      exact mul_le_mul_of_nonneg_right hp.le zero_le
    · rw [he i hh]

theorem grid_weights (T : Grids n) (b : Exponent n) :
    ∃ w, ∀ a, InGrid T a → toColex b ≤ toColex a → transfer (row w) b ≤ transfer (row w) a := by
  have hs (i : Fin n) : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ v : ℝ≥0,
      (v : ℝ) ∈ (T i).points → b i < v → b i + δ ≤ v := by
    obtain ⟨r,hr,hg⟩ := (T i).exists_gap (b i)
    refine ⟨⟨r - b i,(sub_pos.mpr hr).le⟩,sub_pos.mpr hr,fun v hv hlt => ?_⟩
    change (b i : ℝ) + (r - b i) ≤ (v : ℝ)
    linarith [hg _ hv hlt]
  choose d hd he using hs
  exact ⟨weights b d,fun a ha h => weight_compare a b d hd (fun i => he i _ (ha i)) h⟩

theorem pair_weights (a b : Exponent n) (h : toColex b ≤ toColex a) :
    ∃ w, transfer (row w) b ≤ transfer (row w) a := by
  let d := fun i => if b i < a i then a i - b i else 1
  have hd : ∀ i, 0 < d i := by
    intro i
    by_cases hi : b i < a i
    · simp [d,hi]
    · simp [d,hi]
  refine ⟨weights b d,weight_compare a b d hd ?_ h⟩
  intro i hi
  simp [d,hi,add_tsub_cancel_of_le hi.le]

end
end Dulac.Scales
