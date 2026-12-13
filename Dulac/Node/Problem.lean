module

public import Dulac.Node.Compare

@[expose] public section

/-!
# Choosing the sector data

For any prescribed slope, the eigenvalue first fixes an admissible
exponential rate. The spatial radius can then be made small enough
for both contractions. This changes only the lower boundary.
-/

noncomputable section

open Filter Topology Metric

namespace Dulac.Node

open Summability

structure Problem where
  k : ℕ
  rank : 0 < k
  a : ℝ
  ne : a ≠ 0
  E : ℂ → ℂ
  diff : Differentiable ℂ E
  zero : E 0 = 0
  S : ℝ
  pos : 0 < S
  b : ℕ → ℂ → ℂ
  hol : ∀ n, DifferentiableOn ℂ (b n) (ball 0 S)
  mass : ℕ → ℝ
  norm_le : ∀ n x, ‖x‖ < S → ‖b n x‖ ≤ mass n
  summable : Summable mass

namespace Problem

variable (p : Problem)

def M := ∑' n, p.mass n

theorem nonneg_mass (n : ℕ) : 0 ≤ p.mass n :=
  (norm_nonneg _).trans (p.norm_le n 0 (by simpa using p.pos))

structure Matches (D : Data) : Prop where
  rank : D.A.k = p.k
  scalar : D.a = p.a
  low : D.E.f = p.E
  high : ∀ n, (D.b n).f = p.b n

theorem small_radius (C : ℝ) :
    ∃ ε R : ℝ, 0 < R ∧ R < p.S ∧ (∀ x, ‖x‖ ≤ R → ‖p.E x‖ ≤ ε) ∧
      C * (ε + 3 * R ^ (p.k + 1) * p.M) ≤ 1 / 2 ∧ 2 * R * p.M ≤ 1 / 2 := by
  have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), C * t < 1 / 2 := by
    have h := ht.const_mul C
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds (by norm_num))
  have hss : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 p.S := Ioo_mem_nhdsGT p.pos
  obtain ⟨ε, hε, he⟩ := (hss.and hsmall).exists
  have h := (p.diff 0).continuousAt.norm.tendsto
  rw [p.zero, norm_zero] at h
  obtain ⟨r, hr, heq⟩ := Metric.eventually_nhds_iff.mp (h.eventually (gt_mem_nhds hε.1))
  have h₁ : Tendsto (fun t : ℝ => C * (ε + 3 * t ^ (p.k + 1) * p.M)) (𝓝[>] 0) (𝓝 (C * ε)) := by
    simpa using (((((ht.pow (p.k + 1)).const_mul 3).mul_const p.M).const_add ε).const_mul C)
  have h₂ : Tendsto (fun t : ℝ => 2 * t * p.M) (𝓝[>] 0) (𝓝 0) := by simpa using (ht.const_mul 2).mul_const p.M
  have h₃ : ∀ᶠ R in 𝓝[>] (0 : ℝ), R ∈ Set.Ioo 0 (min p.S r) := Ioo_mem_nhdsGT (lt_min p.pos hr)
  obtain ⟨R, hR, h₁, h₂⟩ := (h₃.and ((h₁.eventually (gt_mem_nhds he)).and
    (h₂.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))))).exists
  refine ⟨ε, R, hR.1, lt_of_lt_of_le hR.2 (min_le_left _ _), fun x hx => (heq ?_).le, h₁.le, h₂.le⟩
  rw [dist_zero_right]
  exact hx.trans_lt (hR.2.trans_le (min_le_right _ _))

theorem exists_data {a : ℝ} (ha : 0 < a) (ha' : a < 1) (L : ℝ) :
    ∃ D : Data, p.Matches D ∧ D.A.a = a ∧ L ≤ D.A.L := by
  let A : Domain := ⟨p.k, p.rank, a, ha, ha', 2, le_rfl⟩
  obtain ⟨r, hr, hr'⟩ := exists_between (Real.one_lt_exp_iff.mpr (A.damping_pos (abs_pos.mpr p.ne)))
  obtain ⟨ε, R, hR, hS, hE, h₁, h₂⟩ := p.small_radius (A.price r |p.a| / |p.a|)
  let B : Domain := { A with L := max 2 (max L (2 / R ^ p.k)), large := le_max_left _ _ }
  have hb : 2 ≤ B.L * R ^ B.k := (div_le_iff₀ (pow_pos hR _)).mp ((le_max_right _ _).trans (le_max_right _ _))
  have hx {x : ℂ} (h : x ∈ B.dom 0) : ‖x‖ ≤ R := B.radius_le h hR.le hb
  let E : Piece (B.dom 0) := ⟨p.E, p.diff.differentiableOn, ε, fun _ h => hE _ (hx h)⟩
  let b (n : ℕ) : Piece (B.dom 0) :=
    ⟨p.b n, (p.hol n).mono (fun _ h => mem_ball_zero_iff.mpr ((hx h).trans_lt hS)), p.mass n,
      fun _ h => p.norm_le _ _ ((hx h).trans_lt hS)⟩
  have hm : ∀ n, (∑ j ∈ Finset.range n, (b j).bound) ≤ p.M :=
    fun n => p.summable.sum_le_tsum _ (fun j _ => p.nonneg_mass j)
  let D : Data := ⟨B, p.a, p.ne, r, hr, hr', R, hR, hb, E, p.zero, b, p.M, hm, h₁, h₂⟩
  exact ⟨D, ⟨rfl, rfl, rfl, fun _ => rfl⟩, rfl, (le_max_left _ _).trans (le_max_right _ _)⟩

theorem Matches.refines {p : Problem} {D D' : Data} (h : p.Matches D) (h' : p.Matches D')
    (ha : D'.A.a ≤ D.A.a) (hL : D'.A.L ≤ D.A.L) : D.Refines D' :=
  ⟨h.rank.trans h'.rank.symm, ha, hL, h.scalar.trans h'.scalar.symm, h.low.trans h'.low.symm,
    fun n => (h.high n).trans (h'.high n).symm⟩

theorem Matches.common {p : Problem} {D D' : Data} (h : p.Matches D) (h' : p.Matches D') :
    ∃ H : Data, H.Refines D ∧ H.Refines D' := by
  obtain ⟨H, hm, he, hL⟩ := p.exists_data (D.A.pos.trans_le (le_max_left D.A.a D'.A.a))
    (max_lt D.A.small D'.A.small) (max D.A.L D'.A.L)
  refine ⟨H, hm.refines h (he.symm ▸ le_max_left _ _) ((le_max_left _ _).trans hL),
    hm.refines h' (he.symm ▸ le_max_right _ _) ((le_max_right _ _).trans hL)⟩

end Problem
end Dulac.Node
