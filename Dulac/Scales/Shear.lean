module

public import Dulac.Scales.Refine

@[expose] public section

/-! # Monomial charts from triangular shears (Lemma 6.3) -/

namespace Dulac.Scales

open Dulac.Algebra Dulac.ReturnMap Filter Function
open scoped Topology NNReal

noncomputable section

variable {n : ℕ}

def row (w : Exponent n) : Rows n n :=
  fun i j => if j < i then w i else if i = j then 1 else 0

@[simp] theorem row_diag (w : Exponent n) (i : Fin n) : row w i i = 1 := by simp [row]

def modified (L : Fin n → Germ) (w : Exponent n) (i : Fin n) (t : ℝ) : ℝ :=
  L i t - ∑ j, if _ : j < i then (w i : ℝ) * modified L w j t else 0
termination_by i.val

theorem modified_eq (L : Fin n → Germ) (w : Exponent n) (i : Fin n) (t : ℝ) :
    modified L w i t = L i t - ∑ j, if j < i then (w i : ℝ) * modified L w j t else 0 := by
  rw [modified]
  rfl

theorem recover (L : Fin n → Germ) (w : Exponent n) (i : Fin n) (t : ℝ) :
    L i t = mass (row w i) (fun j => modified L w j t) := by
  have he (j : Fin n) : (row w i j : ℝ) * modified L w j t =
      (if j < i then (w i : ℝ) * modified L w j t else 0) +
        (if j = i then modified L w j t else 0) := by
    rcases lt_trichotomy j i with h | rfl | h
    · simp [row,h,h.ne]
    · simp
    · simp [row,h.not_gt,h.ne,h.ne']
  simp only [mass,he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  linarith [modified_eq L w i t]

variable {L : Fin n → Germ} (w : Exponent n)

theorem Ordered.mod_rate (h : Ordered L) (i : Fin n) : Ratio (modified L w i) (L i) 1 := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hs (j : Fin n) : Ratio (fun t => if j < i then (w i : ℝ) * modified L w j t else 0) (L i) 0 := by
      by_cases hj : j < i
      · simpa [hj] using ((ih _ hj).trans (h.slow hj) (h.top _)).const_mul (w i : ℝ)
      · simp [Ratio,hj]
    let R := fun t => ∑ j, if j < i then (w i : ℝ) * modified L w j t else 0
    have hr : Ratio R (L i) 0 := by
      simpa [Ratio,R,Finset.sum_div] using tendsto_finsetSum Finset.univ (fun j _ => hs j)
    have he : modified L w i = L i - R := funext fun t => modified_eq _ _ _ _
    rw [he]
    simpa using (Ratio.refl (h.top i)).sub hr

theorem Ordered.modified (h : Ordered L) : Ordered (modified L w) := by
  refine ⟨fun i => (h.mod_rate w i).diverges zero_lt_one (h.top i),?_⟩
  intro i j hij
  simpa using ((h.mod_rate w i).trans (h.slow hij) (h.top _)).trans
    ((h.mod_rate w j).inv one_ne_zero) (h.top _)

def Graph.shear (G : Graph) (w : Exponent G.n) : Graph :=
  ⟨G.n,modified G.L w,G.ordered.modified w⟩

theorem Graph.sheared (G : Graph) (w : Exponent G.n) : Refinement G (G.shear w) (row w) :=
  ⟨fun i => ⟨i,by simp⟩,recover G.L w⟩

theorem Anchored.shear {G : Graph} (h : Anchored G) (w : Exponent G.n) : Anchored (G.shear w) := by
  intro i hi
  obtain ⟨A,hA⟩ := h i hi
  refine ⟨A, hA.carry ⟨_,G.sheared w⟩ (G.ordered.top _) ?_⟩
  simpa [Graph.shear] using (G.ordered.mod_rate w i).inv one_ne_zero

end
end Dulac.Scales
