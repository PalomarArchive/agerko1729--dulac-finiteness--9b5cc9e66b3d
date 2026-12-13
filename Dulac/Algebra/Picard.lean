module

public import Dulac.Algebra.ContractDifference

@[expose] public section

/-!
# Picard iteration in the independent algebra

The successive differences admit presentations with geometrically
decreasing costs. Absolute summation constructs the fixed point
without choosing least-cost representatives.
-/

noncomputable section

open Filter Topology

namespace Dulac.Algebra.Param.Contract

variable {n : ℕ} {A : Region n} {G : Grids n} {r δ : ℝ} {p : Param A G r}
  (h : p.Contract δ) (hg : ∀ i, Generated (G i))

include h hg

theorem iterates : ∃ v : ℕ → Family A G r, (∀ k, (v k).cost ≤ δ) ∧
    (∀ T, (v 0).value T = 0) ∧
      ∀ k T, T ∈ A.common → (v (k + 1)).value T = p.value T ((v k).value T) := by
  let W := {w : Family A G r // w.cost ≤ δ}
  let o : W := ⟨Family.const hg p.wide p.grows 0, by simpa using h.pos.le⟩
  let F (w : W) : W := ⟨(h.eval hg w.property).choose, (h.eval hg w.property).choose_spec.1⟩
  let v : ℕ → W := fun k => F^[k] o
  refine ⟨fun k => (v k).val, fun k => (v k).property, fun T => Family.value_const _ _ _ _ _, ?_⟩
  intro k T hT
  change (v (k + 1)).val.value T = _
  rw [show v (k + 1) = F (v k) from Function.iterate_succ_apply' F k o]
  exact (h.eval hg (v k).property).choose_spec.2 T hT

theorem differences (v : ℕ → Family A G r) (hv : ∀ k, (v k).cost ≤ δ)
    (hz : ∀ T, (v 0).value T = 0)
    (he : ∀ k T, T ∈ A.common → (v (k + 1)).value T = p.value T ((v k).value T)) (k : ℕ) :
    ∃ w : Family A G r, w.cost ≤ (δ / 2) * (1 / 2) ^ k ∧
      ∀ T ∈ A.common, w.value T = (v (k + 1)).value T - (v k).value T := by
  induction k with
  | zero =>
    refine ⟨p.term 0, by simpa using h.const, fun T hT => ?_⟩
    rw [he 0 T hT, hz, value_zero, sub_zero]
  | succ k ih =>
    obtain ⟨w, hw, hew⟩ := ih
    obtain ⟨s, hs, hes⟩ := h.diff hg (hv k) (hv (k + 1)) hew
    refine ⟨s, ?_, fun T hT => ?_⟩
    · rw [pow_succ, ← mul_assoc]
      linarith
    rw [hes _ hT, ← he k T hT, ← he (k + 1) T hT]

theorem exists_fixed : ∃ q : Family A G r, q.cost ≤ δ ∧
    ∀ T ∈ A.common, p.value T (q.value T) = q.value T := by
  obtain ⟨v, hv, hz, he⟩ := h.iterates hg
  choose w hw hew using h.differences hg v hv hz he
  have hm : HasSum (fun k : ℕ => δ / 2 * (1 / 2) ^ k) δ := by
    have ht := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left (δ / 2)
    norm_num at ht
    exact ht
  have hs := Summable.of_nonneg_of_le (fun k => (w k).cost_nonneg) hw hm.summable
  let q := Family.seriesSum w hs p.wide p.grows
  have hq : q.cost ≤ δ := by
    rw [Family.cost_seriesSum, ← hm.tsum_eq]
    exact hs.tsum_le_tsum hw hm.summable
  refine ⟨q, hq, fun T hT => ?_⟩
  let z := fun k => (v k).value T
  have ht : Tendsto z atTop (𝓝 (q.value T)) := by
    rw [Family.value_seriesSum _ _ _ _ hT]
    have hd := hs.of_norm_bounded fun k => (w k).norm_value hT
    refine hd.hasSum.tendsto_sum_nat.congr' (Eventually.of_forall fun k => ?_)
    change ∑ i ∈ Finset.range k, (w i).value T = z k
    simp_rw [hew _ T hT]
    rw [Finset.sum_range_sub (fun k => (v k).value T), hz, sub_zero]
  have ht' : Tendsto (fun k => z (k + 1)) atTop (𝓝 (p.value T (q.value T))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with k hk
    have hl := h.lipschitz hg hT (((v k).norm_value hT).trans (hv k)) ((q.norm_value hT).trans hq)
    rw [← he k T hT, ← dist_eq_norm, ← dist_eq_norm] at hl
    exact hl.trans_lt ((half_le_self dist_nonneg).trans_lt hk)
  exact tendsto_nhds_unique ht' (ht.comp (tendsto_add_atTop_nat 1))

end Dulac.Algebra.Param.Contract
