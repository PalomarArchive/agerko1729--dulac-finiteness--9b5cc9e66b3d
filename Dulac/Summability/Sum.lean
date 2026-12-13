module

public import Dulac.Summability.Family
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-!
# Absolutely convergent sums of directional families

At every grade the component functions and their derivatives
converge locally uniformly. The cost of the resulting presentation
is exactly the sum of the costs.
-/

noncomputable section

open Filter Topology

namespace Dulac.Summability.Family

variable {A : Domain} {r : ℝ} {ι : Type*} (p : ι → Family A r)
  (hp : Summable (fun i => (p i).cost))

include hp in
theorem summable_weighted :
    Summable (Function.uncurry (fun i l => r ^ l * ((p i).term l).bound)) :=
  (summable_prod_of_nonneg (fun a => ((p a.1).bound_nonneg a.2).trans ((p a.1).bound_le a.2))).mpr
    ⟨fun i => (p i).summable, hp⟩

include hp in
theorem summable_double_bound : Summable (Function.uncurry (fun i l => ((p i).term l).bound)) :=
  Summable.of_nonneg_of_le (fun a => (p a.1).bound_nonneg a.2) (fun a => (p a.1).bound_le a.2)
    (summable_weighted p hp)

include hp in
theorem summable_bounds (l : ℕ) : Summable (fun i => ((p i).term l).bound) :=
  (summable_double_bound p hp).prod_symm.prod_factor l

def sumTerm (l : ℕ) : Piece (A.dom l) where
  f x := ∑' i, ((p i).term l).f x
  diff := Complex.differentiableOn_tsum_of_summable_norm (summable_bounds p hp l)
    (fun i => ((p i).term l).diff) (A.isOpen_dom l) (fun i => ((p i).term l).norm_le)
  bound := ∑' i, ((p i).term l).bound
  norm_le := by
    intro x hx
    have h i := ((p i).term l).norm_le _ hx
    have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h (summable_bounds p hp l)
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum h (summable_bounds p hp l))

variable (hr : 1 < r)

def seriesSum : Family A r where
  grows := hr
  term := sumTerm p hp
  summable := by
    have h := (summable_weighted p hp).prod_symm.prod
    exact h.congr fun l => tsum_mul_left (a := r ^ l) (f := fun i => ((p i).term l).bound)

theorem cost_seriesSum : (seriesSum p hp hr).cost = ∑' i, (p i).cost := by
  rw [cost]
  exact (tsum_congr fun l => tsum_mul_left.symm).trans (summable_weighted p hp).tsum_comm

theorem value_seriesSum_of_mem {x : ℂ} (hx : ∀ l, x ∈ A.dom l) :
    (seriesSum p hp hr).value x = ∑' i, (p i).value x := by
  have h : Summable (Function.uncurry (fun i l => ((p i).term l).f x)) :=
    (summable_double_bound p hp).of_norm_bounded fun a => ((p a.1).term a.2).norm_le x (hx a.2)
  exact h.tsum_comm

theorem value_seriesSum {x : ℂ} (hx : x ∈ A.common) :
    (seriesSum p hp hr).value x = ∑' i, (p i).value x :=
  value_seriesSum_of_mem p hp hr fun _ => Or.inl hx

theorem hasSum_value_seriesSum {x : ℂ} (hx : x ∈ A.common) :
    HasSum (fun i => (p i).value x) ((seriesSum p hp hr).value x) := by
  rw [value_seriesSum _ _ _ hx]
  exact (hp.of_norm_bounded fun i => (p i).norm_value hx).hasSum

theorem hasSum_deriv_seriesSum {x : ℂ} (hx : x ∈ A.common) :
    HasSum (fun i => deriv (p i).value x) (deriv (seriesSum p hp hr).value x) := by
  have he : (seriesSum p hp hr).value =ᶠ[𝓝 x] fun y => ∑' i, (p i).value y :=
    (A.isOpen_common.eventually_mem hx).mono fun _ hy => value_seriesSum _ _ _ hy
  rw [he.deriv_eq]
  exact Complex.hasSum_deriv_of_summable_norm hp (fun i => (p i).diff) A.isOpen_common
    (fun i _ hy => (p i).norm_value hy) hx

def single (l : ℕ) (f : Piece (A.dom l)) : Family A r where
  grows := hr
  term j :=
    { f := if j = l then f.f else 0
      diff := by
        split
        · rename_i h; subst j; exact f.diff
        · exact differentiableOn_const 0
      bound := if j = l then f.bound else 0
      norm_le := by
        split
        · rename_i h; subst j; exact f.norm_le
        · simp }
  summable := (hasSum_single l (fun j hj => by simp [hj])).summable

@[simp] theorem cost_single (l : ℕ) (f : Piece (A.dom l)) :
    (single hr l f).cost = r ^ l * f.bound := by
  simp [cost, single, mul_ite]

@[simp] theorem value_single (l : ℕ) (f : Piece (A.dom l)) :
    (single hr l f).value = f.f := by
  funext x
  simp [value, single, ite_apply]

end Dulac.Summability.Family
