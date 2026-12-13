module

public import Dulac.Node.Iteration

@[expose] public section

/-!
# Solution of the entire system of coefficient equations

A geometrically convergent series solves all channels on one
domain at one exponential rate. Its traces are the coefficients
of the identity in the fibre variable.
-/

noncomputable section

open Filter Topology

namespace Dulac.Node.Data

open Summability

variable (D : Data)

def seed (n : ℕ) : ℂ := if n = 1 then 1 else 0

abbrev Layer (j : ℕ) := {q : ℕ → D.Fam // ∀ n, (q n).cost ≤ (1 / 2 : ℝ) ^ j}

def layer : (j : ℕ) → D.Layer j
  | 0 => ⟨fun n => Family.const D.grows (seed n), by intro n; simp only [Family.cost_const, pow_zero, seed]; split <;> simp⟩
  | j + 1 =>
    let q := layer j
    ⟨fun n => (D.next q.val n q.property).choose, fun n =>
      (D.next q.val n q.property).choose_spec.1.trans_eq (by rw [pow_succ]; ring)⟩

def term (n j : ℕ) := (D.layer j).val n

theorem layer_trace (n j : ℕ) : (D.term n j).value 0 = if j = 0 then seed n else 0 := by
  cases j with
  | zero => simp [term, layer]
  | succ j => exact (D.next (D.layer j).val n (D.layer j).property).choose_spec.2.1

theorem op_succ (n j : ℕ) {x : ℂ} (hx : x ∈ D.A.common) :
    D.A.op (D.eigen n) (D.term n (j + 1)).value x = D.rhs (fun i => (D.term i j).value x) n x :=
  (D.next (D.layer j).val n (D.layer j).property).choose_spec.2.2 x hx

theorem op_zero (n : ℕ) (x : ℂ) : D.A.op (D.eigen n) (D.term n 0).value x = 0 := by
  have he : (D.term n 0).value = fun _ => seed n := funext fun _ => Family.value_const _ _ _
  rw [he, Domain.op, deriv_const]
  by_cases h : n = 1 <;> simp [seed, eigen, shift, h]

private theorem geometric : HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ j) 2 := by
  have h := hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  norm_num at h
  exact h

theorem summable_layer (n : ℕ) : Summable (fun j => (D.term n j).cost) :=
  Summable.of_nonneg_of_le (fun _ => Family.cost_nonneg _) (fun j => (D.layer j).property n) geometric.summable

def solution (n : ℕ) : D.Fam := Family.seriesSum (D.term n) (D.summable_layer n) D.grows

theorem cost_solution (n : ℕ) : (D.solution n).cost ≤ 2 := by
  rw [solution, Family.cost_seriesSum, ← geometric.tsum_eq]
  exact (D.summable_layer n).tsum_le_tsum (fun j => (D.layer j).property n) geometric.summable

theorem solution_trace (n : ℕ) : (D.solution n).value 0 = seed n := by
  simp [solution, Family.value_seriesSum_zero, layer_trace]

theorem hasSum_rhs {q : ℕ → ℕ → ℂ} {Q : ℕ → ℂ} (h : ∀ n, HasSum (q n) (Q n)) (n : ℕ) (x : ℂ) :
    HasSum (fun j => D.rhs (fun i => q i j) n x) (D.rhs Q n x) := by
  have hs := hasSum_sum (s := Finset.range (n + 1)) fun i _ =>
    ((h (channel n i)).mul_left (channel n i : ℂ)).mul_left (D.weights x i)
  exact ((h n).mul_left _).sub (hs.mul_left _)

theorem solution_eq (n : ℕ) {x : ℂ} (hx : x ∈ D.A.common) :
    D.A.op (D.eigen n) (D.solution n).value x = D.rhs (fun i => (D.solution i).value x) n x := by
  have hp := Family.hasSum_op_seriesSum (D.term n) (D.summable_layer n) D.grows (D.eigen n) hx
  have hq := D.hasSum_rhs (fun i => Family.hasSum_value_seriesSum (D.term i) (D.summable_layer i) D.grows hx) n x
  have ht := (hasSum_nat_add_iff' 1).mpr hp
  simp only [Finset.sum_range_one, D.op_zero, sub_zero, D.op_succ _ _ hx] at ht
  exact ht.unique hq

end Dulac.Node.Data
