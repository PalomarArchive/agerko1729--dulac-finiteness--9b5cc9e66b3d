module

public import Dulac.Algebra.DiskPicard

@[expose] public section

/-!
# Uniform scalar solution with a free parameter

In a normalized equation the extra parameter enters as an
additive linear term. Uniqueness holds on one disc uniformly
over the positive box and the free parameter disc.
-/

noncomputable section

open Filter Topology Metric

namespace Dulac.Algebra

variable {n : ℕ} {A : Region n} {G : Grids n} {r δ : ℝ} {F : Point n → ℂ → ℂ}

theorem Param.Contract.unique_bias {p : Param A G r} (h : p.Contract δ) (hg : ∀ i, Generated (G i))
    {T : CPoint n} (hT : T ∈ A.common) {z w a : ℂ} (hz : ‖z‖ ≤ δ) (hw : ‖w‖ ≤ δ)
    (hz' : p.value T z + a = z) (hw' : p.value T w + a = w) : z = w := by
  have he := h.lipschitz hg hT hz hw
  rw [show p.value T z - p.value T w = z - w by linear_combination hz' - hw'] at he
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (z - w)]))

theorem Param.biased (p : Param A G r) (hg : ∀ i, Generated (G i))
    {d : Point n} (hd : A.admissible d) (hp : ∀ᶠ x in joint n, p.values d x.1 x.2 = F x.1 x.2)
    (h₀ : Tendsto (fun x => F x 0) (orthant n) (𝓝 0))
    (h₁ : Tendsto (fun x => deriv (F x) 0) (orthant n) (𝓝 0)) (a : ℂ) :
    ∃ (s : ℝ) (q : Param (A.shrink s) G r), Tendsto (fun x => q.values d x.1 x.2) (joint n) (𝓝 0) ∧
      ∃ ε > (0 : ℝ), ∀ᶠ x in joint n, ∀ y : ℂ, ‖y‖ < ε →
        (F x.1 y + a * x.2 = y ↔ y = q.values d x.1 x.2) := by
  have hz : (p.term 0).full 0 0 = 0 := tendsto_nhds_unique ((p.term 0).tendsto_values hd)
    (h₀.congr' ((p.traces hd hp).mono fun _ he => he.1.symm))
  have hl : (p.term 1).full 0 0 = 0 := tendsto_nhds_unique ((p.term 1).tendsto_values hd)
    (h₁.congr' ((p.traces hd hp).mono fun _ he => he.2.deriv))
  obtain ⟨s, δ, hδ, hlt⟩ := p.exists_contract_strict hg
  let P := p.trim hg s
  let B := A.shrink s
  let ρ := (δ / 2 - (P.term 0).cost) / (‖a‖ + 1)
  have hρ : 0 < ρ := div_pos (sub_pos.mpr hlt) (by positivity)
  let b := Disk.single hρ 1 (Family.const hg P.wide P.grows a)
  have hb : b.cost + (P.term 0).cost ≤ δ / 2 := by
    simp only [b, Disk.cost_single, Family.cost_const, pow_one]
    have he : (‖a‖ + 1) * ρ = δ / 2 - (P.term 0).cost := mul_div_cancel₀ _ (by positivity)
    linarith
  obtain ⟨Q, hQ, he⟩ := hδ.exists_bias hg b hb
  have heq {T : CPoint n} (hT : T ∈ B.common) {z : ℂ} (hz : ‖z‖ ≤ ρ) :
      P.value T (Q.value T z) + a * z = Q.value T z := by
    simpa only [b, Disk.value_single, Family.value_const, pow_one] using he T hT z hz
  have hc := B.eventually_common hd
  have ht : Tendsto (Region.values d (Q.term 0).value) (orthant n) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun x => 2 * ‖F x 0‖)
    · filter_upwards [hc, p.traces hd hp] with x hx htx
      have hzero : ‖(0 : ℂ)‖ ≤ ρ := by simpa using hρ.le
      have hb := heq hx hzero
      rw [mul_zero, add_zero] at hb
      have he := hδ.solution_bound hg hx ((Q.norm_value hx hzero).trans hQ) hb
      rw [p.value_trim hg hz hl hx, p.value_zero, htx.1, Param.value_zero] at he
      exact he
    simpa using h₀.norm.const_mul 2
  have hzero := tendsto_nhds_unique ((Q.term 0).tendsto_values hd) ht
  have hlim := Q.toParam.tendsto_values hd
  rw [hzero] at hlim
  obtain ⟨X, hX, Y, hY, hxy⟩ := eventually_prod_iff.mp hp
  obtain ⟨ε, hε, hsmall⟩ := Metric.eventually_nhds_iff.mp hY
  refine ⟨s, Q.toParam, hlim, min δ ε, lt_min hδ.pos hε, ?_⟩
  filter_upwards [tendsto_fst.eventually hX, tendsto_fst.eventually hc, joint_radius hρ]
    with x hx hT hu y hy
  have hy' := lt_of_lt_of_le hy (min_le_left _ _)
  have hval : p.value (Region.coords d x.1) y = F x.1 y :=
    hxy hx (hsmall (show dist y 0 < ε by rw [dist_zero_right]; exact hy.trans_le (min_le_right _ _)))
  rw [← hval, ← p.value_trim hg hz hl hT]
  exact ⟨fun h => hδ.unique_bias hg hT hy'.le ((Q.norm_value hT hu.le).trans hQ) h (heq hT hu.le),
    fun h => by rw [h]; exact heq hT hu.le⟩

theorem InParam.biased (hF : InParam F)
    (h₀ : Tendsto (fun x => F x 0) (orthant n) (𝓝 0))
    (h₁ : Tendsto (fun x => deriv (F x) 0) (orthant n) (𝓝 0)) (a : ℂ) :
    ∃ f : Point n → ℂ → ℂ, InParam f ∧ Tendsto (fun x => f x.1 x.2) (joint n) (𝓝 0) ∧
      ∃ ε > (0 : ℝ), ∀ᶠ x in joint n, ∀ y : ℂ, ‖y‖ < ε →
        (F x.1 y + a * x.2 = y ↔ y = f x.1 x.2) := by
  obtain ⟨D, hD⟩ := hF
  obtain ⟨A, r, p, hm, hp⟩ := hD D.center D.center_mem
  obtain ⟨s, q, ht, ε, hε, he⟩ := p.biased D.generated (hm.admissible D.center_mem p.wide) hp h₀ h₁ a
  refine ⟨q.values D.center, ⟨D, fun d hd => ?_⟩, ht, ε, hε, he⟩
  obtain ⟨B, u, w, hB, hw⟩ := hD d hd
  obtain ⟨t, v, _, η, hη, hv⟩ := w.biased D.generated (hB.admissible hd w.wide) hw h₀ h₁ a
  refine ⟨_, _, v, hB.shrink t, ?_⟩
  filter_upwards [he, hv, ht.eventually (ball_mem_nhds _ (lt_min hε hη))] with x hx hy hz
  obtain ⟨ha, hb⟩ := lt_min_iff.mp (mem_ball_zero_iff.mp hz)
  exact ((hy _ hb).mp ((hx _ ha).mpr rfl)).symm

end Dulac.Algebra
