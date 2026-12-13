module

public import Dulac.Node.Real

@[expose] public section

/-!
# Lateral normalization of a finitely prepared saddle-node

The input field has an ordinary analytic remainder after a finite
normalization. This proof constructs a complex lateral coordinate
directly and places every positive section germ in the chamber
algebra. The equation holds on the whole real rectangle.
-/

noncomputable section

open Filter Topology Set

namespace Dulac.Node

theorem exists_fiber {k : ℕ} (hk : 0 < k) {P : Polynomial ℝ} (hp : P.eval 0 ≠ 0)
    {B : ℝ × ℝ → ℝ} (hB : AnalyticAt ℝ B 0) : Nonempty (SaddleNode.Fiber k P B) := by
  obtain ⟨p, hrank, hP, hB⟩ := exists_problem hk hp hB
  obtain ⟨D, hD, _, _⟩ := p.exists_data (a := 1 / 2) (by norm_num) (by norm_num) 2
  let S := p.S
  have hS : 0 < S := p.pos
  have he := (D.error_tendsto.comp D.A.real_tendsto).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 32 by norm_num))
  have he' : ∀ᶠ x : ℝ in 𝓝[>] 0, (x : ℂ) ∈ D.A.common ∧ D.error x < 1 / 32 ∧ x < S :=
    D.A.eventually_real.and (he.and (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hS)))
  obtain ⟨r, hr, hrad⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp he'
  let s := S / 4
  have hs : 0 < s := by unfold s; positivity
  have hy {y : ℝ} (hy : y ∈ Ioo (-s) s) : |y / S| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos hS, div_le_iff₀ hS]
    have h := abs_lt.mpr hy
    change |y| < S / 4 at h
    linarith
  have hu {y : ℝ} (h : y ∈ Ioo (-s) s) : ‖((y / S : ℝ) : ℂ)‖ ≤ 1 / 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hy h
  have hj {y : ℝ} (h : y ∈ Ioo (-s) s) : |y / S| < 1 / 2 := (hy h).trans_lt (by norm_num)
  have hc {y : ℝ} (h : y ∈ Ioo 0 s) : y ∈ Ioo (-s) s := ⟨(neg_neg_of_pos hs).trans h.1, h.2⟩
  have hmul (y : ℝ) : (S : ℂ) * ((y / S : ℝ) : ℂ) = (y : ℂ) := by
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hS.ne']
  refine ⟨⟨r, s, hr, hs, D.realPhi S, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro z hz
    exact D.analytic_realPhi S (hrad hz.1).1 (hj hz.2)
  · rintro ⟨x, y⟩ ⟨hx, hy'⟩
    have hh := (D.near (hrad hx).1 (hu hy')).trans_lt (hrad hx).2.1
    change ‖(S : ℂ) * D.phi x ((y / S : ℝ) : ℂ) - (y : ℂ)‖ < S / 4 / 8
    rw [← hmul y, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hS.le]
    exact (mul_lt_mul_of_pos_left hh hS).trans_eq (by ring)
  · rintro ⟨x, y⟩ ⟨hx, hy'⟩
    rw [(D.partials S hS.ne' (hrad hx).1 (hj hy')).2]
    have hh := (D.near_deriv (hrad hx).1 (hu hy')).trans_lt (hrad hx).2.1
    have h := (Complex.abs_re_le_norm _).trans_lt hh
    rw [Complex.sub_re, Complex.one_re, abs_lt] at h
    linarith [h.1]
  · rintro ⟨x, y⟩ ⟨hx, hy'⟩
    have hp : (D.a : ℂ) + D.E.f x = (P.eval x : ℝ) := by rw [hD.scalar, hD.low]; exact hP x
    have hb : (S : ℂ) * series (D.weights x) ((y / S : ℝ) : ℂ) = B (x, y) := by
      have hh := hB x (y / S) (by rw [abs_of_pos hx.1]; exact (hrad hx).2.2.le)
        ((hy hy').trans (by norm_num))
      change (S : ℂ) * _ = (B (x, S * (y / S)) : ℂ) at hh
      rw [mul_div_cancel₀ _ hS.ne'] at hh
      rw [show D.weights x = fun n => p.b n x from funext fun n => congrFun (hD.high n) _]
      exact hh
    have h := D.real_equation S hS.ne' (hrad hx).1 (hj hy') hp hb
    rw [hD.rank, hrank] at h
    exact h
  · intro c h
    have ht := (D.phi_limit (hu (hc h))).const_mul (S : ℂ)
    rw [hmul c] at ht
    exact ht
  · intro c h
    exact (hD.inChamber ((hu (hc h)).trans (by norm_num))).scale (S : ℂ)

end Dulac.Node
