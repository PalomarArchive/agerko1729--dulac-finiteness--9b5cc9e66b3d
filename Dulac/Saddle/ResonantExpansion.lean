module

public import Dulac.Saddle.BranchingSeries
public import Dulac.Saddle.ResonantSolver

@[expose] public section

/-! # Absolute convergence of the expansion for the first integral -/

noncomputable section

open Filter Topology Set Dulac.Summability

namespace Dulac.Saddle.Resonance

abbrev Branch := Unit ⊕ Pair
abbrev Path := Tree.Node Pair Branch

namespace Solver
open Channel
variable {P : Problem} (S : Solver P)

def start (j : Pair) : S.State :=
  ⟨reduce P.ρ j.1 j.2,S.baseTerm (P.source j) (carry P.ρ j.1 j.2)⟩

lemma start_cost (j : Pair) : (S.start j).cost ≤ |P.source j| := by
  change (S.baseTerm _ _).cost ≤ _
  rw [cost_baseTerm]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ S.pos.le S.unit)

namespace State
variable {S} (t : S.State)

def diagonal : S.State := ⟨t.i,S.times t.solve (-t.i.damping P.k) P.k⟩

def addTerm (j : Pair) : S.State :=
  ⟨reduce P.ρ (t.i.x+j.1) (t.i.y+j.2),S.times t.solve (t.rate * P.coupling j)
    (carry P.ρ (t.i.x+j.1) (t.i.y+j.2) + 1)⟩

def child : Branch → S.State := Sum.elim (fun _ ↦ t.diagonal) t.addTerm

lemma diagonal_cost : t.diagonal.cost ≤ S.R * P.loss * (S.price*t.cost) := by
  refine (S.cost_times_le t.solve (-t.i.damping P.k) P.rank).trans ?_
  rw [abs_neg,abs_of_nonneg (damping_nonneg _ _)]
  calc
    _ = S.R * (t.i.damping P.k * t.solve.cost) := by ring
    _ ≤ S.R * (P.loss * (S.price*t.cost)) := mul_le_mul_of_nonneg_left t.damping_cost S.pos.le
    _ = _ := by ring

lemma addTerm_cost (j : Pair) : (t.addTerm j).cost ≤ |P.coupling j| * (S.R*S.price*t.cost) := by
  refine (S.cost_times_le t.solve _ (Nat.zero_lt_succ _)).trans ?_
  rw [abs_mul]
  calc
    _ = |P.coupling j| * S.R * (|t.rate| * t.solve.cost) := by ring
    _ ≤ |P.coupling j| * S.R * (S.price * t.cost) :=
      mul_le_mul_of_nonneg_left t.rate_cost (mul_nonneg (abs_nonneg _) S.pos.le)
    _ = _ := by ring

lemma branch_cost : Summable (fun j ↦ (t.child j).cost) ∧
    (∑' j, (t.child j).cost) ≤ 1/2 * t.cost := by
  let B := fun j ↦ (t.child j).cost
  have hs := P.hcoupling.mul_right (S.R*S.price*t.cost)
  have h₁ : Summable (B ∘ Sum.inl) := (hasSum_fintype _).summable
  have h₂ : Summable (B ∘ Sum.inr) :=
    Summable.of_nonneg_of_le (fun j ↦ (t.addTerm j).p.cost_nonneg) t.addTerm_cost hs
  have hh : (∑' j, (t.addTerm j).cost) ≤ P.size * (S.R*S.price*t.cost) := by
    unfold Problem.size
    rw [←tsum_mul_right]
    exact h₂.tsum_le_tsum t.addTerm_cost hs
  refine ⟨Summable.sum B h₁ h₂,?_⟩
  change (∑' j, B j) ≤ _
  rw [h₁.tsum_sum h₂]
  change (∑' _ : Unit, t.diagonal.cost) + (∑' j, (t.addTerm j).cost) ≤ _
  rw [tsum_fintype]
  simp only [Finset.univ_unique,Finset.sum_singleton]
  refine (add_le_add t.diagonal_cost hh).trans ?_
  calc
    _ = (S.R*S.price*(P.loss+P.size)) * t.cost := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right S.small t.p.cost_nonneg

end State

def tree : Tree Pair Branch S.State where
  start := S.start
  step := State.child
  cost := State.cost
  nonneg t := t.p.cost_nonneg
  initial := Summable.of_nonneg_of_le (fun i ↦ (S.start i).p.cost_nonneg) S.start_cost P.hsource
  branch t := t.branch_cost.1
  gain t := t.branch_cost.2

abbrev node (j : Path) := S.tree.run j

lemma summable : Summable (fun j ↦ (S.node j).cost) := S.tree.summable

lemma summable_correction : Summable (fun j ↦ (S.node j).correction.cost) :=
  Summable.of_nonneg_of_le (fun j ↦ (S.node j).correction.cost_nonneg)
    (fun j ↦ (S.node j).correction_cost) (S.summable.mul_left _)

end Solver
end Dulac.Saddle.Resonance
