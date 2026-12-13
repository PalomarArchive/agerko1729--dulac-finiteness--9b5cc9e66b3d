module

public import Dulac.Recovery.Polynomials

@[expose] public section

/-!
# Stability of the low coefficients of an exponential polynomial

A fixed positive gap after a low power allows us to estimate its coefficient
by sampling on the real axis. The high powers are controlled *as a group* by
the maximum principle, so their individual coefficients need no bounds.
-/

noncomputable section

namespace Dulac.Recovery

universe u

lemma Core.gain_real_lower (d : Core) {t k : ℝ} (ht : 0 ≤ t) (hk : d.κ ≤ k) :
    t - (k * Real.log (1 + t) + 1) ≤ d.gain ((d.L + t : ℝ) : ℂ) := by
  have hp := d.Lpos
  have ht' : 0 < 1 + t := by linarith
  have hl : 0 < d.L + t := by linarith
  have hlog : Real.log (d.L + t) - Real.log d.L - Real.log (1 + t) ≤ 1 / d.L := by
    rw [← Real.log_div hl.ne' hp.ne', ← Real.log_div (div_ne_zero hl.ne' hp.ne') ht'.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ ht', div_le_iff₀ hp]
    have he : (1 / d.L + 1) * (1 + t) * d.L = (1 + d.L) * (1 + t) := by
      field_simp
    rw [he]
    linarith [mul_nonneg hp.le ht]
  have h₁ := mul_le_mul_of_nonneg_left hlog d.pos.le
  have h₂ := mul_le_mul_of_nonneg_right hk (Real.log_nonneg (show 1 ≤ 1+t by linarith))
  have h₃ : d.κ * (1 / d.L) ≤ 1 := by
    rw [mul_one_div]
    exact (div_le_one hp).mpr d.lt.le
  simp only [Core.gain, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg hl.le]
  linarith

/-- Uniform in the boundary parameter and all winding parameters at most `k`. -/
lemma exists_sample {k a b : ℝ} (hk : 0 < k) (ha : 0 ≤ a) (hab : a < b) :
    ∃ t > (0 : ℝ), ∀ d : Core, d.κ ≤ k →
      Real.exp (-b * d.gain ((d.L + t : ℝ) : ℂ)) ≤ Real.exp (-a * t) / 2 := by
  have hb := ha.trans_lt hab
  let c := (b - a) / (2 * b * k)
  have hc : 0 < c := div_pos (sub_pos.mpr hab) (by positivity)
  have he : b*k*c = (b-a)/2 := by dsimp [c]; field_simp
  let B := b*k*(c-1-Real.log c) + b + Real.log 2
  let t := (|B| + 1) / ((b-a)/2)
  have hdiff : 0 < (b-a)/2 := by linarith
  have ht : 0 < t := div_pos (by positivity) hdiff
  have ht' : B ≤ t*((b-a)/2) := by
    rw [show t*((b-a)/2) = |B|+1 from div_mul_cancel₀ _ hdiff.ne']
    exact (le_abs_self B).trans (le_add_of_nonneg_right zero_le_one)
  have hlog := Real.log_le_sub_one_of_pos (mul_pos hc (show 0 < 1+t by linarith))
  rw [Real.log_mul hc.ne' (by positivity)] at hlog
  refine ⟨t, ht, fun d hd ↦ ?_⟩
  rw [← Real.exp_log (by norm_num : (0 : ℝ)<2), ← Real.exp_sub, Real.exp_le_exp]
  have hm := mul_le_mul_of_nonneg_left (d.gain_real_lower ht.le hd) hb.le
  have hj := mul_le_mul_of_nonneg_left hlog (mul_nonneg hb.le hk.le)
  have hx := congrArg (fun x : ℝ ↦ x*t) he
  dsimp only [B] at ht'
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma Core.norm_erase (d : Core) {a M : ℝ} (ha : 0 ≤ a) {p : ℝ →₀ E}
    (hM : ∀ T ∈ d.domain, ‖eval T p‖ ≤ M) :
    ∀ T ∈ d.domain, ‖eval T (p.erase a)‖ ≤ M + Real.exp (-a * d.L) * ‖p a‖ := by
  intro T hT
  rw [Finsupp.erase_eq_sub_single, map_sub, eval_single]
  exact (norm_sub_le _ _).trans (add_le_add (hM T hT) (d.norm_term ha _ hT))

lemma leading_bound {k a b : ℝ} (hk : 0 < k) (ha : 0 ≤ a) (hab : a < b) :
    ∃ C > (0 : ℝ), ∀ (d : Core), d.κ ≤ k →
      ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V] (p : ℝ →₀ V),
      (∀ x ∈ (p.erase a).support, b ≤ x) → ∀ M, (∀ T ∈ d.domain, ‖eval T p‖ ≤ M) →
      Real.exp (-a * d.L) * ‖p a‖ ≤ C * M := by
  obtain ⟨t, ht, hs⟩ := exists_sample hk ha hab
  let A := Real.exp (-a*t)
  have hA : 0 < A := Real.exp_pos _
  refine ⟨(2+A)/A, by positivity, ?_⟩
  intro d hd V _ _ p hp M hM
  let T : ℂ := ((d.L + t : ℝ) : ℂ)
  have hT : T ∈ d.domain := d.real_mem (lt_add_of_pos_right _ ht)
  let W := Real.exp (-a * d.L) * ‖p a‖
  have hW : 0 ≤ W := by positivity
  have hM' : 0 ≤ M := (norm_nonneg _).trans (hM T hT)
  have hterm : W*A = ‖power a T • p a‖ := by
    rw [norm_smul, norm_power]
    simp only [T, Complex.ofReal_re, mul_add, Real.exp_add, W, A]
    ring
  have hrest : ‖eval T (p.erase a)‖ ≤ (M+W)*(A/2) :=
    (d.poly_decay (ha.trans hab.le) hp (d.norm_erase ha hM) hT).trans
      (mul_le_mul_of_nonneg_left (hs d hd) (add_nonneg hM' hW))
  have hm : W*A ≤ M + (M+W)*(A/2) := by
    rw [hterm, ← eval_single, show Finsupp.single a (p a) = p - p.erase a from
      eq_sub_of_add_eq (Finsupp.single_add_erase _ _), map_sub]
    exact (norm_sub_le _ _).trans (add_le_add (hM T hT) hrest)
  change W ≤ _
  rw [div_mul_eq_mul_div, le_div_iff₀ hA]
  linarith

/-- A constant depending only on a *finite* initial segment of the support,
a cutoff and an upper bound for the winding parameter. -/
theorem low_bound {k b : ℝ} (hk : 0 < k) (s : Finset ℝ)
    (hs : ∀ a ∈ s, 0 ≤ a ∧ a < b) :
    ∃ C > (0 : ℝ), ∀ (d : Core), d.κ ≤ k →
      ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V] (p : ℝ →₀ V),
      (∀ x ∈ p.support, x ∈ s ∨ b ≤ x) → ∀ M, (∀ T ∈ d.domain, ‖eval T p‖ ≤ M) →
      ∀ a ∈ s, Real.exp (-a * d.L) * ‖p a‖ ≤ C * M := by
  classical
  induction s using Finset.induction_on_min with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | insert a s hmin ih =>
    obtain ⟨ha, hab⟩ := hs a (Finset.mem_insert_self ..)
    obtain ⟨C, hc, hC⟩ := ih (fun x hx ↦ hs x (Finset.mem_insert_of_mem hx))
    let B := (insert b s).min' (Finset.insert_nonempty ..)
    have haB : a < B := by
      have hj : B ∈ insert b s := Finset.min'_mem _ _
      rcases Finset.mem_insert.mp hj with he | hj
      · exact he ▸ hab
      · exact hmin B hj
    obtain ⟨D, hd, hD⟩ := leading_bound.{u} hk ha haB
    refine ⟨max D (C*(1+D)), hd.trans_le (le_max_left _ _), ?_⟩
    intro d hdk V _ _ p hp M hM x hx
    have hM' : 0 ≤ M := (norm_nonneg _).trans
      (hM _ (d.real_mem (lt_add_one d.L)))
    have hq (y : ℝ) (hy : y ∈ (p.erase a).support) : y ∈ s ∨ b ≤ y := by
      rw [Finsupp.support_erase, Finset.mem_erase] at hy
      simpa only [Finset.mem_insert, hy.1, false_or] using hp y hy.2
    have hqp (y : ℝ) (hy : y ∈ (p.erase a).support) : B ≤ y := by
      rcases hq y hy with h | h
      · exact Finset.min'_le _ y (Finset.mem_insert_of_mem h)
      · exact (Finset.min'_le _ b (Finset.mem_insert_self ..)).trans h
    have hfirst := hD d hdk V p hqp M hM
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hfirst.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hM')
    · have hbnd : ∀ T ∈ d.domain, ‖eval T (p.erase a)‖ ≤ (1+D)*M := by
        intro T hT
        exact (d.norm_erase ha hM T hT).trans (by linarith)
      have he := hC d hdk V (p.erase a) hq _ hbnd x hx
      rw [Finsupp.erase_ne (hmin x hx).ne', ← mul_assoc] at he
      exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hM')

end Dulac.Recovery
