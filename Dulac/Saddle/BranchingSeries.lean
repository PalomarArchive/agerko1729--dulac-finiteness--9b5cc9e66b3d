module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-!
# Neumann series with a summable family of contributions at each node

The path index preserves each individual monomial. This avoids a
formal convolution or collecting powers before proving convergence.
-/

noncomputable section

open Filter

namespace Dulac.Saddle.Resonance

structure Tree (I J S : Type) where
  start : I → S
  step : S → J → S
  cost : S → ℝ
  nonneg : ∀ s, 0 ≤ cost s
  initial : Summable (fun i ↦ cost (start i))
  branch : ∀ s, Summable (fun i ↦ cost (step s i))
  gain : ∀ s, (∑' i, cost (step s i)) ≤ 1/2 * cost s

namespace Tree
variable {I J S : Type} (B : Tree I J S)

def Level (I J : Type) : ℕ → Type
  | 0 => I
  | n+1 => Level I J n × J

def eval : (n : ℕ) → Level I J n → S
  | 0, i => B.start i
  | n+1, a => B.step (eval n a.1) a.2

abbrev Node (I J : Type) := Σ n : ℕ, Level I J n

def run (i : Node I J) := B.eval i.1 i.2

lemma levels (n : ℕ) : Summable (fun i ↦ B.cost (B.eval n i)) ∧
    (∑' i, B.cost (B.eval n i)) ≤ (1/2:ℝ)^n * ∑' i, B.cost (B.start i) := by
  induction n with
  | zero => exact ⟨B.initial,by simp [eval,Level]⟩
  | succ n ih =>
    let G (i : Level I J n × J) := B.cost (B.step (B.eval n i.1) i.2)
    have hs : Summable (fun i : Level I J n ↦ ∑' j, G (i,j)) :=
      Summable.of_nonneg_of_le (fun i ↦ tsum_nonneg fun _ ↦ B.nonneg _)
        (fun i ↦ B.gain (B.eval n i)) (ih.1.mul_left (1/2))
    have hg : Summable G :=
      (summable_prod_of_nonneg (f := G) fun _ ↦ B.nonneg _).mpr ⟨fun i ↦ B.branch (B.eval n i),hs⟩
    refine ⟨hg,?_⟩
    change (∑' i, G i) ≤ _
    rw [hg.tsum_prod,pow_succ',mul_assoc]
    refine le_trans (hs.tsum_le_tsum (fun i ↦ B.gain (B.eval n i)) (ih.1.mul_left (1/2))) ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left ih.2 (by norm_num)

lemma summable : Summable (fun i ↦ B.cost (B.run i)) := by
  refine (summable_sigma_of_nonneg (fun _ ↦ B.nonneg _)).mpr
    ⟨fun n ↦ (B.levels n).1,?_⟩
  exact Summable.of_nonneg_of_le (fun n ↦ tsum_nonneg fun _ ↦ B.nonneg _)
    (fun n ↦ (B.levels n).2)
    ((summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_right _)

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

lemma of_bound {f : S → E} {C : ℝ} (h : ∀ s, ‖f s‖ ≤ C * B.cost s) :
    Summable (fun i ↦ f (B.run i)) :=
  (B.summable.mul_left C).of_norm_bounded fun i ↦ h (B.run i)

/-- A defect passed on to all the children cancels in the full sum. -/
theorem telescope {f g : S → E} (hf : Summable (fun i ↦ f (B.run i)))
    (hg : Summable (fun i ↦ g (B.run i)))
    (he : ∀ s, f s + (∑' j, g (B.step s j)) = g s) :
    (∑' i, f (B.run i)) = ∑' i, g (B.start i) := by
  let F (n : ℕ) := ∑' i, f (B.eval n i)
  let G (n : ℕ) := ∑' i, g (B.eval n i)
  have hF : Summable F := (hf.hasSum.sigma (fun n ↦ (hf.sigma_factor n).hasSum)).summable
  have hG : Summable G := (hg.hasSum.sigma (fun n ↦ (hg.sigma_factor n).hasSum)).summable
  have hG' : Summable (fun n ↦ G (n+1)) := (summable_nat_add_iff 1).mpr hG
  have hv (n : ℕ) : F n + G (n+1) = G n := by
    let H (i : Level I J n × J) := g (B.step (B.eval n i.1) i.2)
    have hH : Summable H := hg.sigma_factor (n+1)
    have h₁ : Summable (fun i ↦ f (B.eval n i)) := hf.sigma_factor n
    have h₂ : Summable (fun i ↦ ∑' j, H (i,j)) := hH.prod
    change (∑' i, f (B.eval n i)) + (∑' i, H i) = ∑' i, g (B.eval n i)
    rw [hH.tsum_prod,←h₁.tsum_add h₂]
    exact tsum_congr fun i ↦ he (B.eval n i)
  rw [hf.tsum_sigma]
  change (∑' n, F n) = G 0
  apply add_right_cancel (b := ∑' n, G (n+1))
  rw [←hF.tsum_add hG',←hG.tsum_eq_zero_add]
  exact tsum_congr hv

end Tree
end Dulac.Saddle.Resonance
