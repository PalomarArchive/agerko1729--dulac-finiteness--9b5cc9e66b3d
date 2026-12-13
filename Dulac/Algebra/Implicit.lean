module

public import Dulac.Algebra.Picard

@[expose] public section

/-!
# Regular scalar implicit solutions (Proposition 4.14)

Pointwise uniqueness identifies all directions with the solution
chosen at the chamber centre. The final equivalence is uniform in
a neighbourhood of parameter zero.
-/

noncomputable section

open Filter Topology

namespace Dulac.Algebra

variable {n : ℕ} {A : Region n} {G : Grids n} {r : ℝ} {F : Point n → ℂ → ℂ}

theorem Param.fixed (p : Param A G r) (hg : ∀ i, Generated (G i))
    {d : Point n} (hd : A.admissible d) (hp : ∀ᶠ x in joint n, p.values d x.1 x.2 = F x.1 x.2)
    (h₀ : Tendsto (fun x => F x 0) (orthant n) (𝓝 0))
    (h₁ : Tendsto (fun x => deriv (F x) 0) (orthant n) (𝓝 0)) :
    ∃ (s : ℝ) (q : Family (A.shrink s) G r), Tendsto (Region.values d q.value) (orthant n) (𝓝 0) ∧
      ∀ᶠ x in joint n, F x.1 x.2 = x.2 ↔ x.2 = Region.values d q.value x.1 := by
  have hz : (p.term 0).full 0 0 = 0 := tendsto_nhds_unique ((p.term 0).tendsto_values hd)
    (h₀.congr' ((p.traces hd hp).mono fun _ he => he.1.symm))
  have hl : (p.term 1).full 0 0 = 0 := tendsto_nhds_unique ((p.term 1).tendsto_values hd)
    (h₁.congr' ((p.traces hd hp).mono fun _ he => he.2.deriv))
  obtain ⟨s, δ, hδ⟩ := p.exists_contract hg
  obtain ⟨q, hq, he⟩ := hδ.exists_fixed hg
  have hc := (A.shrink s).eventually_common hd
  refine ⟨s, q, ?_, ?_⟩
  · apply squeeze_zero_norm' (a := fun x => 2 * ‖F x 0‖)
    · filter_upwards [hc, (p.traces hd hp)] with x hx htx
      have hb := hδ.solution_bound hg hx ((q.norm_value hx).trans hq) (he _ hx)
      rw [p.value_trim hg hz hl hx, p.value_zero, htx.1] at hb
      exact hb
    simpa using h₀.norm.const_mul 2
  filter_upwards [hp, tendsto_fst.eventually hc, joint_radius hδ.pos] with x hv hx hsmall
  change p.value (Region.coords d x.1) x.2 = F x.1 x.2 at hv
  rw [← hv, ← p.value_trim hg hz hl hx]
  constructor
  · intro h
    exact hδ.unique hg hx hsmall.le ((q.norm_value hx).trans hq) h (he _ hx)
  · intro h
    rw [h]
    exact he _ hx

theorem InParam.fixed (hF : InParam F)
    (h₀ : Tendsto (fun x => F x 0) (orthant n) (𝓝 0))
    (h₁ : Tendsto (fun x => deriv (F x) 0) (orthant n) (𝓝 0)) :
    ∃ y : Point n → ℂ, InChamber y ∧ Tendsto y (orthant n) (𝓝 0) ∧
      ∀ᶠ x in joint n, F x.1 x.2 = x.2 ↔ x.2 = y x.1 := by
  obtain ⟨D, hD⟩ := hF
  obtain ⟨A, r, p, hm, hp⟩ := hD D.center D.center_mem
  obtain ⟨s, q, ht, he⟩ := p.fixed D.generated (hm.admissible D.center_mem p.wide) hp h₀ h₁
  let y := Region.values D.center q.value
  refine ⟨y, ⟨D, fun d hd => ?_⟩, ht, he⟩
  obtain ⟨B, u, w, hB, hw⟩ := hD d hd
  obtain ⟨t, v, _, hv⟩ := w.fixed D.generated (hB.admissible hd w.wide) hw h₀ h₁
  refine ⟨_, _, v, hB.shrink t, ?_⟩
  filter_upwards [(tendsto_id.prodMk ht).eventually (he.and hv)] with x hx
  exact (hx.2.mp (hx.1.mpr rfl)).symm

/-- Regular implicit solution and uniform pointwise uniqueness. -/
theorem InParam.implicit (hF : InParam F)
    (h₀ : Tendsto (fun x => F x 0) (orthant n) (𝓝 0)) {a : ℂ}
    (h₁ : Tendsto (fun x => deriv (F x) 0) (orthant n) (𝓝 a)) (ha : a ≠ 0) :
    ∃ y : Point n → ℂ, InChamber y ∧ Tendsto y (orthant n) (𝓝 0) ∧
      ∀ᶠ x in joint n, F x.1 x.2 = 0 ↔ x.2 = y x.1 := by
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
  obtain ⟨y, hy, ht, he⟩ := hH.fixed hH₀ hH₁
  refine ⟨y, hy, ht, ?_⟩
  filter_upwards [he] with x hx
  simpa [H, ha] using hx

end Dulac.Algebra
