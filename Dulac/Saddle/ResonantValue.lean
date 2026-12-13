module

public import Dulac.Saddle.ResonantOverlap

@[expose] public section

/-! # Evaluation and cancellation of the terms of the first integral -/

noncomputable section

open Set Filter Topology Dulac.Summability

namespace Dulac.Saddle.Resonance
open Axis

lemma term_bound (z : Point) (hz : ‖z‖ ≤ 1) (m n : ℕ) : ‖Finite.term m n z‖ ≤ 1 := by
  rw [Finite.term,norm_mul,norm_pow,norm_pow]
  exact (mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (norm_nonneg _) ((norm_fst_le z).trans hz))).trans
      (pow_le_one₀ (norm_nonneg _) ((norm_snd_le z).trans hz))

def evaluate (c : Pair → ℝ) (z : Point) := ∑' j, c j * Finite.term j.1 j.2 z

lemma evaluate_sum {c : Pair → ℝ} (hc : Summable (fun i ↦ |c i|)) {z : Point} (hz : ‖z‖ ≤ 1) :
    HasSum (fun j ↦ (c j:ℂ) * (Finite.term j.1 j.2 z:ℂ)) (evaluate c z:ℂ) := by
  have hb : Summable (fun j ↦ c j * Finite.term j.1 j.2 z) := hc.of_norm_bounded fun j ↦ by
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (term_bound z hz _ _)
  simpa only [Complex.ofRealCLM_apply,Complex.ofReal_mul,evaluate] using
    Complex.ofRealCLM.hasSum hb.hasSum

abbrev Problem.w (P : Problem) := Channel.base P.ρ

variable {P : Problem} {S : Solver P}

namespace Solver.State

variable (t : S.State) (z : Point)

def drive := (t.i.mon z:ℂ) * t.p.value (P.w z)
def out := (t.i.mon z:ℂ) * t.correction.value (P.w z)
def residue := t.drive z - ∑' j, (t.child j).drive z

lemma drive_bound (hz : ‖z‖ ≤ 1) (hw : (P.w z:ℂ) ∈ S.A.common) : ‖t.drive z‖ ≤ t.cost := by
  rw [drive,norm_mul,Complex.norm_real]
  exact (mul_le_of_le_one_left (norm_nonneg _) (term_bound z hz _ _)).trans (t.p.norm_value hw)

lemma out_bound (hz : ‖z‖ ≤ 1) (hw : (P.w z:ℂ) ∈ S.A.common) :
    ‖t.out z‖ ≤ t.correction.cost := by
  rw [out,norm_mul,Complex.norm_real]
  exact (mul_le_of_le_one_left (norm_nonneg _) (term_bound z hz _ _)).trans
    (t.correction.norm_value hw)

lemma residue_bound (hz : ‖z‖ ≤ 1) (hw : (P.w z:ℂ) ∈ S.A.common) :
    ‖t.residue z‖ ≤ 2*t.cost := by
  have hb := t.branch_cost
  have hi := (hb.1.of_norm_bounded fun j ↦ (t.child j).drive_bound z hz hw).norm
  have he : ‖∑' j, (t.child j).drive z‖ ≤ 1/2*t.cost :=
    (norm_tsum_le_tsum_norm hi).trans
      ((hi.tsum_le_tsum (fun j ↦ (t.child j).drive_bound z hz hw) hb.1).trans hb.2)
  exact (norm_sub_le _ _).trans ((add_le_add (t.drive_bound z hz hw) he).trans
    (by have := t.p.cost_nonneg; change 0 ≤ t.cost at this; linarith))

lemma diagonal_drive :
    t.diagonal.drive z = -t.i.damping P.k * (P.w z:ℂ)^P.k * t.i.mon z * t.solve.value (P.w z) := by
  unfold drive diagonal
  dsimp only
  rw [Solver.value_times,Complex.ofReal_neg]
  ring

lemma addTerm_drive (j : Pair) :
    (t.addTerm j).drive z = ((P.coupling j:ℂ)*Finite.term j.1 j.2 z) *
      (t.rate * (P.w z:ℂ) * t.i.mon z * t.solve.value (P.w z)) := by
  let m := t.i.x+j.1
  let n := t.i.y+j.2
  have he : (Channel.reduce P.ρ m n).mon z * P.w z ^ Channel.carry P.ρ m n =
      t.i.mon z * Finite.term j.1 j.2 z := by
    rw [Problem.w,Channel.split]
    simp only [Channel.mon,Finite.term,m,n,pow_add]
    ring
  have hc := congrArg Complex.ofReal he
  push_cast at hc
  unfold drive addTerm
  dsimp only
  rw [Solver.value_times,Complex.ofReal_mul,pow_succ]
  change ((Channel.reduce P.ρ m n).mon z:ℂ) * ((t.rate:ℂ)*(P.coupling j:ℂ)*
    ((P.w z:ℂ)^Channel.carry P.ρ m n * P.w z) * t.solve.value (P.w z)) = _
  linear_combination (t.rate:ℂ) * P.coupling j * P.w z * t.solve.value (P.w z) * hc

lemma residue_eq (hz : ‖z‖ ≤ 1) :
    t.residue z = t.i.mon z * (t.p.value (P.w z) +
      (t.i.damping P.k * (P.w z:ℂ)^P.k - t.rate * P.w z * evaluate P.coupling z) *
        t.solve.value (P.w z)) := by
  have hr := (evaluate_sum P.hcoupling hz).mul_right
    (t.rate * (P.w z:ℂ) * t.i.mon z * t.solve.value (P.w z))
  let f (j : Branch) := (t.child j).drive z
  have h₁ : HasSum (f ∘ Sum.inl) (t.diagonal.drive z) := by
    change HasSum (fun _ : Unit ↦ t.diagonal.drive z) _
    simp
  have h₂ : HasSum (f ∘ Sum.inr)
      ((evaluate P.coupling z:ℂ) * (t.rate * (P.w z:ℂ) * t.i.mon z * t.solve.value (P.w z))) :=
    hr.congr_fun fun j ↦ t.addTerm_drive z j
  change t.drive z - (∑' j, f j) = _
  rw [(h₁.sum h₂).tsum_eq,diagonal_drive,drive]
  ring

end Solver.State

namespace Solver
variable (S : Solver P)

def value (z : Point) := ∑' i, (S.node i).out z

lemma summable_out {z : Point} (hz : ‖z‖ ≤ 1) (hw : (P.w z:ℂ) ∈ S.A.common) :
    Summable (fun i ↦ (S.node i).out z) :=
  S.summable_correction.of_norm_bounded fun i ↦ (S.node i).out_bound z hz hw

lemma start_drive (j : Pair) (z : Point) :
    (S.start j).drive z = (P.source j:ℂ)*Finite.term j.1 j.2 z := by
  unfold State.drive start
  dsimp only
  rw [value_baseTerm,mul_left_comm,←Complex.ofReal_pow,←Complex.ofReal_mul,
    Problem.w,Channel.split]

/-- All the residual terms collapse to the analytic source. -/
theorem total {z : Point} (hz : ‖z‖ ≤ 1) (hw : (P.w z:ℂ) ∈ S.A.common) :
    HasSum (fun i ↦ (S.node i).residue z) (evaluate P.source z:ℂ) := by
  have hf := S.tree.of_bound (f := fun t ↦ t.residue z) (fun t ↦ t.residue_bound z hz hw)
  have hg : Summable (fun i ↦ (S.node i).drive z) :=
    S.summable.of_norm_bounded fun i ↦ (S.node i).drive_bound z hz hw
  have h := S.tree.telescope (f := fun t ↦ t.residue z) (g := fun t ↦ t.drive z)
    hf hg (fun _ ↦ sub_add_cancel _ _)
  have hh := (evaluate_sum P.hsource hz).congr_fun (fun j ↦ S.start_drive j z)
  exact (h.trans hh.tsum_eq) ▸ hf.hasSum

theorem value_eq (T : Solver P) {z : Point} (hw : (P.w z:ℂ) ∈ (S.overlap T).A.common) :
    S.value z = T.value z := by
  apply tsum_congr
  intro i
  have hi := (S.overlap T).path_eq i
  unfold State.out
  rw [hi.1,(S.overlap T).correction_eq hi hw]

end Solver
end Dulac.Saddle.Resonance
