module

public import Dulac.Algebra.Biased

@[expose] public section

/-!
# Inversion in an ordinary complex parameter

The inverse belongs to the class with the same number of positive
coordinates. Both identities hold uniformly on product neighborhoods.
-/

noncomputable section

open Filter Topology Metric

namespace Dulac.Algebra.InParam

variable {n : ℕ} {F : Point n → ℂ → ℂ}

theorem inverse_joint (hF : InParam F)
    (h₀ : Tendsto (fun x => F x 0) (orthant n) (𝓝 0)) {a : ℂ}
    (h₁ : Tendsto (fun x => deriv (F x) 0) (orthant n) (𝓝 a)) (ha : a ≠ 0) :
    ∃ G : Point n → ℂ → ℂ, InParam G ∧ Tendsto (fun x => G x.1 x.2) (joint n) (𝓝 0) ∧
      (∀ᶠ x in joint n, F x.1 (G x.1 x.2) = x.2) ∧
      ∀ᶠ x in joint n, G x.1 (F x.1 x.2) = x.2 := by
  let H := fun x z => z - a⁻¹ * F x z
  have hH : InParam H := (analytic analyticAt_id).sub ((lift (InChamber.const _)).mul hF)
  have hH₀ : Tendsto (fun x => H x 0) (orthant n) (𝓝 0) := by
    simpa [H] using (h₀.const_mul a⁻¹).neg
  have hH₁ : Tendsto (fun x => deriv (H x) 0) (orthant n) (𝓝 0) := by
    have h := (h₁.const_mul a⁻¹).const_sub 1
    rw [inv_mul_cancel₀ ha, sub_self] at h
    refine h.congr' ?_
    filter_upwards [hF.differentiable] with x hx
    exact ((hasDerivAt_id _).sub (hx.hasDerivAt.const_mul a⁻¹)).deriv.symm
  obtain ⟨G, hG, ht, ε, hε, he⟩ := hH.biased hH₀ hH₁ a⁻¹
  refine ⟨G, hG, ht, ?_, ?_⟩
  · filter_upwards [he, ht.eventually (ball_mem_nhds 0 hε)] with x hx hz
    have h := (hx _ (mem_ball_zero_iff.mp hz)).mpr rfl
    dsimp only [H] at h
    apply mul_left_cancel₀ (inv_ne_zero ha)
    linear_combination -h
  have hft := hF.tendsto
  rw [hF.zero.constant_eq h₀] at hft
  filter_upwards [(tendsto_fst.prodMk hft).eventually he, joint_radius hε] with x hx hz
  exact ((hx x.2 hz).mp (sub_add_cancel _ _)).symm

theorem inverse (hF : InParam F)
    (h₀ : Tendsto (fun x => F x 0) (orthant n) (𝓝 0)) {a : ℂ}
    (h₁ : Tendsto (fun x => deriv (F x) 0) (orthant n) (𝓝 a)) (ha : a ≠ 0) :
    ∃ G : Point n → ℂ → ℂ, InParam G ∧ Tendsto (fun x => G x 0) (orthant n) (𝓝 0) ∧
      ∀ᶠ x in joint n, G x.1 (F x.1 x.2) = x.2 := by
  obtain ⟨G, hG, ht, _, he⟩ := hF.inverse_joint h₀ h₁ ha
  exact ⟨G, hG, ht.comp (tendsto_id.prodMk tendsto_const_nhds), he⟩

end Dulac.Algebra.InParam
