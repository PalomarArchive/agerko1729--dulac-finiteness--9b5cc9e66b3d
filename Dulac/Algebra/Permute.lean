module

public import Dulac.Algebra.Powers

@[expose] public section

/-!
# Permutations of coordinates and exact division

The power map of a permutation has singleton fibres on the image of
the grid. This identifies the expansion of the permuted function.
-/

noncomputable section

open Filter Topology
open scoped NNReal

namespace Dulac.Algebra

variable {n : ℕ} (τ : Equiv.Perm (Fin n))

def permMatrix : Rows n n := fun i => Pi.single (τ i) 1

theorem permMatrix_active : ∀ i, ∃ j, 0 < permMatrix τ i j :=
  fun i => ⟨τ i, by simp [permMatrix]⟩

theorem transfer_permMatrix (α : Exponent n) :
    transfer (permMatrix τ) α = α ∘ τ.symm := by
  funext j
  unfold transfer
  rw [Finset.sum_eq_single (τ.symm j)]
  · simp [permMatrix]
  · intro k _ hk
    have hn : j ≠ τ k := fun e => hk (by simp [e])
    simp [permMatrix, Pi.single_eq_of_ne hn]
  · simp

theorem InChamber.expansion_perm {f : Point n → ℂ} (hf : InChamber f) (β : Exponent n) :
    (hf.reindex τ).expansion β = hf.expansion (β ∘ τ) := by
  let D := hf.choose
  have hD : D.Represents f := hf.choose_spec
  let M := permMatrix τ
  have hm := permMatrix_active τ
  let c : Point n := fun _ => 1
  have hc : ∀ i, 0 < c i := fun _ => zero_lt_one
  have he : (fun x : Point n => f (x ∘ τ)) =ᶠ[orthant n] f ∘ mapInput M c := by
    refine Eventually.of_forall fun x => congrArg f ?_
    funext i
    simp [mapInput, M, permMatrix, c, monomial_single]
  rw [(hf.reindex τ).expansion_congr (hf.monomial M hm hc) he, hf.collect M hm hD hc,
    Finset.sum_eq_single (β ∘ τ)]
  · simp [c, Dulac.Algebra.monomial]
  · intro a ha hn
    have h := ((mem_fibre M hm D.grids).mp ha).2
    rw [transfer_permMatrix] at h
    exact (hn (funext fun i => by simpa using congrFun h (τ i))).elim
  · intro h
    have hn : ¬ InGrid D.grids (β ∘ τ) := by
      intro he
      apply h
      refine (mem_fibre M hm D.grids).mpr ⟨he, ?_⟩
      rw [transfer_permMatrix]
      funext i
      simp
    rw [hf.expansion_outside hD hn, mul_zero]

/-- The quotient agrees with multiplication by a negative power on the orthant. -/
def quotient (α : Exponent n) (f : Point n → ℂ) : Point n → ℂ := f / physicalPower α

theorem quotient_cancel (α : Exponent n) (f : Point n → ℂ) :
    physicalPower α * quotient α f =ᶠ[orthant n] f := by
  filter_upwards [eventually_pos n] with x hx
  exact mul_div_cancel₀ (f x) (Complex.ofReal_ne_zero.mpr (monomial_pos hx α).ne')

theorem InChamber.expansion_quotient {f : Point n → ℂ} (hf : InChamber f)
    {α : Exponent n} (hq : InChamber (quotient α f)) (β : Exponent n) :
    hq.expansion β = hf.expansion (α + β) := by
  rw [← InChamber.expansion_power_mul α hq,
    ((InChamber.power α).mul hq).expansion_congr hf (quotient_cancel α f)]

theorem InChamber.divide_coord {f : Point n → ℂ} (hf : InChamber f) (i : Fin n) (r : ℝ≥0)
    (hlo : ∀ α, α i < r → hf.expansion α = 0) : InChamber (quotient (Pi.single i r) f) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let τ := Equiv.swap i (Fin.last n)
    have hlo' : ∀ α, α (Fin.last n) < r → (hf.reindex τ).expansion α = 0 := by
      intro α ha
      rw [hf.expansion_perm τ]
      exact hlo _ (by simpa [τ] using ha)
    refine (((hf.reindex τ).divide_last r hlo').reindex τ).congr ?_
    filter_upwards [eventually_pos _] with x hx
    have he : (x ∘ τ) ∘ τ = x := by funext j; simp [τ]
    change ((x (τ (Fin.last n)) ^ (-(r : ℝ)) : ℝ) : ℂ) * f ((x ∘ τ) ∘ τ) = _
    rw [he]
    simp [τ, quotient, physicalPower, monomial_single, Real.rpow_neg (hx i).le, div_eq_inv_mul]

end Dulac.Algebra
