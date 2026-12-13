module

public import Dulac.Algebra.DiskDifference

@[expose] public section

/-!
# Picard iteration with one free parameter

The radius of the free parameter pays for the additional
constant error in the fixed-point equation.
-/

noncomputable section

open Filter Topology

namespace Dulac.Algebra.Param.Contract

variable {n : ℕ} {A : Region n} {G : Grids n} {r ρ δ : ℝ} {p : Param A G r}

structure State (A : Region n) (G : Grids n) (r ρ δ : ℝ) where
  u : Disk A G r ρ
  w : Disk A G r ρ
  le : u.cost + 2 * w.cost ≤ δ

theorem State.bound (s : State A G r ρ δ) : s.u.cost + s.w.cost ≤ δ := by
  linarith [s.le, s.w.cost_nonneg]

variable (h : p.Contract δ) (hg : ∀ i, Generated (G i))

def next (s : State A G r ρ δ) : State A G r ρ δ where
  u := s.u.plus s.w
  w := (h.increment hg s.bound).choose
  le := by
    rw [Disk.cost_plus]
    linarith [(h.increment hg s.bound).choose_spec.1, s.le]

theorem next_cost (s : State A G r ρ δ) : (h.next hg s).w.cost ≤ s.w.cost / 2 :=
  (h.increment hg s.bound).choose_spec.1

theorem next_value (s : State A G r ρ δ) {T : CPoint n} (hT : T ∈ A.common) {z : ℂ} (hz : ‖z‖ ≤ ρ) :
    (h.next hg s).u.value T z = s.u.value T z + s.w.value T z ∧
      (h.next hg s).w.value T z = p.value T ((h.next hg s).u.value T z) - p.value T (s.u.value T z) := by
  have he : (h.next hg s).u.value T z = s.u.value T z + s.w.value T z := s.u.value_plus s.w hT hz
  exact ⟨he, by rw [he]; exact (h.increment hg s.bound).choose_spec.2 T hT z hz⟩

include h hg in
theorem exists_bias (b : Disk A G r ρ) (hb : b.cost + (p.term 0).cost ≤ δ / 2) :
    ∃ q : Disk A G r ρ, q.cost ≤ δ ∧ ∀ T ∈ A.common, ∀ z : ℂ, ‖z‖ ≤ ρ →
      p.value T (q.value T z) + b.value T z = q.value T z := by
  let o : State A G r ρ δ :=
    ⟨b.const hg 0, b.plus (Disk.single b.positive 0 (p.term 0)), by
      simp only [Disk.cost_const, norm_zero, Disk.cost_plus, Disk.cost_single, pow_zero, mul_one, zero_add]
      linarith⟩
  let u := fun k => (h.next hg)^[k] o
  have hu k : u (k + 1) = h.next hg (u k) := Function.iterate_succ_apply' _ _ _
  have hw k : (u k).w.cost ≤ δ / 2 * (1 / 2) ^ k := by
    induction k with
    | zero => simpa [u, o, Disk.cost_plus] using hb
    | succ k ih =>
      rw [hu, pow_succ, ← mul_assoc]
      linarith [h.next_cost hg (u k)]
  have hm : HasSum (fun k : ℕ => δ / 2 * (1 / 2) ^ k) δ := by
    have ht := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left (δ / 2)
    norm_num at ht
    exact ht
  have hs := Summable.of_nonneg_of_le (fun k => (u k).w.cost_nonneg) hw hm.summable
  let q := Disk.seriesSum (fun k => (u k).w) hs
  have hq : q.cost ≤ δ := by
    rw [Disk.cost_seriesSum]
    exact (hs.tsum_le_tsum hw hm.summable).trans_eq hm.tsum_eq
  refine ⟨q, hq, fun T hT z hz => ?_⟩
  let v := fun k => (u k).u.value T z
  have hbound (k) : ‖v k‖ ≤ δ :=
    ((u k).u.norm_value hT hz).trans ((le_add_of_nonneg_right (u k).w.cost_nonneg).trans (u k).bound)
  have hv (k) : v (k + 1) = v k + (u k).w.value T z ∧
      (u (k + 1)).w.value T z = p.value T (v (k + 1)) - p.value T (v k) := by
    simp only [v, hu]
    exact h.next_value hg (u k) hT hz
  have hv₀ : v 0 = 0 := by simp [v, u, o]
  have he (k) : v (k + 1) = p.value T (v k) + b.value T z := by
    induction k with
    | zero =>
      rw [(hv 0).1, hv₀, zero_add, value_zero]
      change (b.plus _).value T z = _
      rw [Disk.value_plus _ _ hT hz, Disk.value_single, pow_zero, mul_one, add_comm]
    | succ k ih =>
      rw [(hv (k + 1)).1, (hv k).2]
      linear_combination ih
  have ht : Tendsto v atTop (𝓝 (q.value T z)) := by
    rw [Disk.value_seriesSum _ _ hT hz]
    have hd := hs.of_norm_bounded fun k => (u k).w.norm_value hT hz
    refine hd.hasSum.tendsto_sum_nat.congr' (Eventually.of_forall fun k => ?_)
    have hw (i : ℕ) : (u i).w.value T z = v (i + 1) - v i := by rw [(hv i).1, add_sub_cancel_left]
    change ∑ i ∈ Finset.range k, (u i).w.value T z = v k
    simp_rw [hw]
    rw [Finset.sum_range_sub, hv₀, sub_zero]
  have ht' : Tendsto (fun k => p.value T (v k)) atTop (𝓝 (p.value T (q.value T z))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with k hk
    have hl := h.lipschitz hg hT (hbound k) ((q.norm_value hT hz).trans hq)
    rw [← dist_eq_norm, ← dist_eq_norm] at hl
    exact hl.trans_lt ((half_le_self dist_nonneg).trans_lt hk)
  exact tendsto_nhds_unique ((ht'.add_const _).congr' (Eventually.of_forall fun k => (he k).symm))
    (ht.comp (tendsto_add_atTop_nat 1))

end Dulac.Algebra.Param.Contract
