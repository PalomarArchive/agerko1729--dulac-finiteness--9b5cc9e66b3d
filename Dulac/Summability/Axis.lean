module

public import Dulac.Saddle.DirectionalTransfer

@[expose] public section

/-! # The positive real axis and admissible slopes -/

noncomputable section

open Filter Topology Set

namespace Dulac.Summability

theorem Domain.eventually_real (A : Domain) : ∀ᶠ t : ℝ in 𝓝[>] 0, (t : ℂ) ∈ A.common := by
  have h : Tendsto (fun t : ℝ => t ^ A.k) (𝓝[>] 0) (𝓝 0) := by
    simpa [A.rank.ne'] using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).pow A.k
  filter_upwards [self_mem_nhdsWithin, h.eventually (gt_mem_nhds (inv_pos.mpr A.Lpos))] with t hp ht
  left
  simp only [Domain.proj, Domain.coord, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact (lt_inv_comm₀ A.Lpos (pow_pos hp _)).mpr ht

theorem Domain.real_tendsto (A : Domain) : Tendsto Complex.ofReal (𝓝[>] 0) (𝓝[A.common] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousAt.continuousWithinAt, A.eventually_real⟩

theorem Domain.eventually_orthant (A : Domain) :
    ∀ᶠ x : Algebra.Point 1 in Algebra.orthant 1, (x 0 : ℂ) ∈ A.common := by
  have h : Tendsto (fun x : Algebra.Point 1 => x 0) (Algebra.orthant 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨Algebra.tendsto_coord 0, (Algebra.eventually_pos 1).mono fun _ hx => hx 0⟩
  exact h.eventually A.eventually_real

theorem exists_slope {k : ℕ} (hk : 0 < k) {d : ℝ} (hd : d ∈ Ioo 0 (size k)) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ A : Domain, A.k = k → A.a = a → A.CanRotate d := by
  have h : Tendsto (fun a : ℝ => 2 * Real.arctan a) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((Real.continuous_arctan.tendsto 0).const_mul 2).mono_left nhdsWithin_le_nhds)
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨a, ha, he⟩ := (hs.and (h.eventually (gt_mem_nhds (mul_pos (Nat.cast_pos.mpr hk) hd.1)))).exists
  refine ⟨a, ha.1, ha.2, fun A h₁ h₂ => Domain.canRotate_iff.mpr ?_⟩
  rw [h₁, h₂, div_lt_iff₀ (Nat.cast_pos.mpr hk), mul_comm d]
  exact ⟨he, hd.2⟩

end Dulac.Summability
