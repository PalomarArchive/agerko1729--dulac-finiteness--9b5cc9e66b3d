module

public import Dulac.Algebra.ParamEval

@[expose] public section

/-!
# Uniform contraction after restriction

The constant and linear errors have vanishing trace. The radius
is chosen as a positive quantity tending to zero that dominates
twice the cost of the restricted constant error. On these discs
the majorant for the derivative tends to zero.
-/

noncomputable section

open Filter Topology
open scoped NNReal

namespace Dulac.Algebra.Param

variable {n : ℕ} {A : Region n} {G : Grids n} {r : ℝ}
  (p : Param A G r) (hg : ∀ i, Generated (G i))

def speed (δ : ℝ) (k : ℕ) := (k : ℝ) * δ ^ (k - 1)

@[simp] theorem speed_zero (δ : ℝ) : speed δ 0 = 0 := by simp [speed]
@[simp] theorem speed_one (δ : ℝ) : speed δ 1 = 1 := by simp [speed]

theorem speed_succ (δ : ℝ) (k : ℕ) : speed δ (k + 1) = speed δ k * δ + δ ^ k := by
  cases k with
  | zero => simp
  | succ k => simp only [speed, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]; ring

theorem speed_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) : 0 ≤ speed δ k :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hδ _)

theorem speed_le {δ ρ : ℝ} (hδ : 0 ≤ δ) (hρ : 0 < ρ) (h : δ ≤ ρ / 2) (k : ℕ) :
    speed δ k ≤ (2 / ρ) * ρ ^ k := by
  induction k with
  | zero => simpa using (show 0 ≤ 2 / ρ by positivity)
  | succ k ih =>
    rw [speed_succ, pow_succ]
    calc
      _ ≤ (2 / ρ) * ρ ^ k * (ρ / 2) + ρ ^ k :=
        add_le_add (mul_le_mul ih h hδ (by positivity))
          (pow_le_pow_left₀ hδ (h.trans (half_le_self hρ.le)) _)
      _ = _ := by field_simp; ring

structure Contract (δ : ℝ) : Prop where
  pos : 0 < δ
  le : δ ≤ p.ρ
  const : (p.term 0).cost ≤ δ / 2
  summable : Summable (fun k => (p.term k).cost * speed δ k)
  half : (∑' k, (p.term k).cost * speed δ k) ≤ 1 / 2

def trimTerm (s : ℝ) (k : ℕ) : Family (A.shrink s) G r :=
  if k ≤ 1 then (p.term k).traceFamily hg s
  else (p.term k).restrict (A.shrink_refines s) p.wide (fun _ => Set.Subset.rfl) p.grows le_rfl

theorem cost_trimTerm (s : ℝ) (k : ℕ) : (p.trimTerm hg s k).cost =
    if k ≤ 1 then ((p.term k).traceFamily hg s).cost else (p.term k).cost := by
  unfold trimTerm
  split <;> rfl

theorem cost_trimTerm_le (s : ℝ) (k : ℕ) : (p.trimTerm hg s k).cost ≤ 2 * (p.term k).cost := by
  rw [cost_trimTerm]
  split
  · exact (p.term k).cost_traceFamily_le hg s
  · linarith [(p.term k).cost_nonneg]

def trim (s : ℝ) : Param (A.shrink s) G r where
  term := p.trimTerm hg s
  ρ := p.ρ
  pos := p.pos
  summable := by
    refine Summable.of_nonneg_of_le
      (fun _ => mul_nonneg (Family.cost_nonneg _) (pow_nonneg p.pos.le _)) (fun k => ?_) (p.summable.mul_left 2)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (p.cost_trimTerm_le hg s k) (pow_nonneg p.pos.le _)

theorem value_trim (h₀ : (p.term 0).full 0 0 = 0) (h₁ : (p.term 1).full 0 0 = 0)
    {s : ℝ} {T : CPoint n} (hT : T ∈ (A.shrink s).common) (z : ℂ) :
    (p.trim hg s).value T z = p.value T z := by
  refine tsum_congr fun k => congrArg (· * z ^ k) ?_
  change (p.trimTerm hg s k).value T = _
  unfold trimTerm
  split
  · rename_i h
    rw [Family.value_traceFamily _ _ _ ((A.shrink_refines s).common_subset hT)]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [h₀, sub_zero]
    · rw [show k = 1 by omega, h₁, sub_zero]
  · rfl

theorem exists_contract_strict : ∃ s δ, (p.trim hg s).Contract δ ∧ ((p.trim hg s).term 0).cost < δ / 2 := by
  let D := fun s => 2 * ((p.term 0).traceFamily hg s).cost + Real.exp (-s)
  have hpos s : 0 < D s :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (Family.cost_nonneg _)) (Real.exp_pos _)
  have ht : Tendsto D atTop (𝓝 0) := by
    simpa [D] using (((p.term 0).cost_traceFamily_tendsto hg).const_mul 2).add
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  have hsmall := ht.eventually (gt_mem_nhds (half_pos p.pos))
  let u := fun s k => (p.trimTerm hg s k).cost * speed (D s) k
  have hb {s} (hs : D s ≤ p.ρ / 2) k : ‖u s k‖ ≤ (4 / p.ρ) * ((p.term k).cost * p.ρ ^ k) := by
    have h := speed_nonneg (hpos s).le k
    rw [show ‖u s k‖ = u s k from Real.norm_of_nonneg (mul_nonneg (Family.cost_nonneg _) h)]
    refine (mul_le_mul (p.cost_trimTerm_le hg s k) (speed_le (hpos s).le p.pos hs k)
      h (mul_nonneg (by norm_num) (Family.cost_nonneg _))).trans_eq ?_
    ring
  have hu : ∀ k, Tendsto (fun s => u s k) atTop (𝓝 0) := by
    intro k
    by_cases he : k ≤ 1
    · have hd : Tendsto (fun s => speed (D s) k) atTop (𝓝 (speed 0 k)) :=
        (ht.pow (k - 1)).const_mul (k : ℝ)
      simpa [u, cost_trimTerm, he] using ((p.term k).cost_traceFamily_tendsto hg).mul hd
    · have hk : k - 1 ≠ 0 := by omega
      simpa [u, cost_trimTerm, he, speed, hk] using ((ht.pow (k - 1)).const_mul (k : ℝ)).const_mul (p.term k).cost
  have hv := tendsto_tsum_of_dominated_convergence (p.summable.mul_left (4 / p.ρ)) hu
    (hsmall.mono fun s hs => hb hs.le)
  rw [tsum_zero] at hv
  obtain ⟨s, hs, ht⟩ := (hsmall.and (hv.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))).exists
  have hlt : ((p.trim hg s).term 0).cost < D s / 2 := by
    change ((p.term 0).traceFamily hg s).cost < D s / 2
    unfold D
    linarith [Real.exp_pos (-s)]
  exact ⟨s, D s, ⟨hpos s, hs.le.trans (half_le_self p.pos.le), hlt.le,
    (p.summable.mul_left (4 / p.ρ)).of_norm_bounded (hb hs.le), ht.le⟩, hlt⟩

theorem exists_contract : ∃ s δ, (p.trim hg s).Contract δ := by
  obtain ⟨s, δ, h, _⟩ := p.exists_contract_strict hg
  exact ⟨s, δ, h⟩

end Dulac.Algebra.Param
