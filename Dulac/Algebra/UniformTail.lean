module

public import Dulac.Algebra.Independent
public import Dulac.Recovery.Shrinking

@[expose] public section

/-!
# The divided remainder on a fixed narrower winding region

Uniform in the summand baseline and in the other variables. On a fibre
outside the scalar summand core, the full summand bound replaces the
decay estimate. The factor exponential in the baseline is polynomial
in the summand index.
-/

noncomputable section

namespace Dulac.Algebra

open Recovery

variable {b r : ℝ} {q p : Core}

/-- Exponential cost in the baseline. No upper bound on the source
summand baseline `d.L` is required. -/
theorem shifted_gain (h : Gap q p b r) (d : Core) (hk : d.κ = q.κ) (hL : q.L ≤ d.L)
    {T : ℂ} (hT : T ∈ p.domain) :
    -b * d.gain T ≤ b * q.κ * (Real.log p.L - Real.log q.L) + b * d.L - r * T.re := by
  have hl := Real.log_le_log p.Lpos (hT.1.le.trans (Complex.re_le_norm _))
  have he := mul_le_mul_of_nonneg_right h.angle (sub_nonneg.mpr hl)
  have ha := mul_le_mul_of_nonneg_left (Real.log_le_log q.Lpos hL) (mul_nonneg h.bpos.le q.pos.le)
  have hg := mul_nonneg (sub_nonneg.mpr h.lt.le) hT.2.le
  have hp := mul_nonneg (sub_nonneg.mpr h.lt.le) p.Lpos.le
  unfold Core.gain at hg ⊢
  rw [hk]
  linarith

/-- Uniform estimate of the type used in Lemma 4.5. The value may be
taken anywhere on the common restricted domain, even away from the
shrinking core, provided it agrees with the pure series on that core. -/
theorem uniform_tail (G : Grid) (h : Gap q p b r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : Core), d.κ = q.κ → q.L ≤ d.L →
      ∀ (f : Ser G d ℂ) (M : ℝ) (T : ℂ), T ∈ p.domain → ∀ (z : ℂ), ‖f‖ ≤ M → ‖z‖ ≤ M →
        (∀ hx : T ∈ d.domain, z = Ser.point G d ℂ ⟨T, hx⟩ f) →
        ‖z - eval T (Ser.cut G d ℂ b f).val‖ ≤
          C * Real.exp (b * d.L) * Real.exp (-r * T.re) * M := by
  obtain ⟨D, hd, hD⟩ := Ser.coeff_bound.{0} (b := b) q.pos G
  obtain ⟨F, hf, hF⟩ := Ser.cut_bound.{0} G (b := b) q.pos
  let B := b * q.κ * (Real.log p.L - Real.log q.L)
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg h.bpos.le q.pos.le)
    (sub_nonneg.mpr (Real.log_le_log q.Lpos h.baseline))
  let C := max (1 + F) (1 + (G.low b).card * D)
  have hC : 0 ≤ C := (show 0 ≤ 1 + F by positivity).trans (le_max_left _ _)
  refine ⟨C * Real.exp B, mul_nonneg hC (Real.exp_nonneg _),
    fun d hk hL f M T hT z hfm hzm hz => ?_⟩
  have hm := (norm_nonneg f).trans hfm
  let v := B + b * d.L - r * T.re
  have hv : -b * d.gain T ≤ v := shifted_gain h d hk hL hT
  have hR : 0 < T.re := p.Lpos.trans hT.1
  suffices hs : ‖z - eval T (Ser.cut G d ℂ b f).val‖ ≤ C * (Real.exp v * M) by
    simpa only [v, sub_eq_add_neg, Real.exp_add, neg_mul, mul_assoc] using hs
  by_cases hx : T ∈ d.domain
  · have he : z - eval T (Ser.cut G d ℂ b f).val =
        Ser.point G d ℂ ⟨T, hx⟩ (Ser.tail G d ℂ b f) := by
      rw [hz hx, Ser.tail_apply, map_sub, Ser.point_fromPoly]
    have ht : ‖Ser.tail G d ℂ b f‖ ≤ C * M := by
      rw [Ser.tail_apply]
      have hu := (hF d hk.le ℂ f).trans (mul_le_mul_of_nonneg_left hfm hf)
      refine (norm_sub_le _ _).trans <|
        le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left (1 + F) _) hm)
      linarith
    rw [he]
    calc
      _ ≤ ‖Ser.tail G d ℂ b f‖ * Real.exp (-b * d.gain T) := Ser.decay_tail h.bpos.le ⟨T, hx⟩ f
      _ ≤ C * M * Real.exp v :=
        mul_le_mul ht (Real.exp_le_exp.mpr hv) (Real.exp_nonneg _) (mul_nonneg hC hm)
      _ = _ := by ring
  · have hdiff : ∀ a : ℝ, 0 ≤ a → a ≤ b → a * (d.L - T.re) ≤ v := by
      intro a ha hab
      rcases le_total d.L T.re with he | he
      · have hgain := d.gain_nonpos_of_not_mem he hx
        exact (mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr he)).trans
          ((mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr h.bpos.le) hgain).trans hv)
      · have hle := mul_le_mul_of_nonneg_right hab (sub_nonneg.mpr he)
        have he' := mul_le_mul_of_nonneg_right h.lt.le hR.le
        unfold v
        linarith
    have hpos : 0 ≤ v := by simpa using hdiff 0 le_rfl h.bpos.le
    have hzm' := hzm.trans (le_mul_of_one_le_left hm (Real.one_le_exp_iff.mpr hpos))
    have hterm (a : ℝ) (ha : a ∈ G.low b) :
        ‖power a T • Ser.coeff G d ℂ a f‖ ≤ D * (Real.exp v * M) := by
      obtain ⟨ha, hab⟩ := Grid.mem_low.mp ha
      have he : Real.exp (-a * T.re) * Real.exp (a * d.L) ≤ Real.exp v := by
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith [hdiff a (G.nonneg a ha) hab.le]
      rw [norm_smul, norm_power]
      calc
        _ ≤ Real.exp (-a * T.re) * ((D * Real.exp (a * d.L)) * M) :=
          mul_le_mul_of_nonneg_left ((hD d hk.le ℂ f a hab).trans
            (mul_le_mul_of_nonneg_left hfm (by positivity))) (Real.exp_nonneg _)
        _ = D * ((Real.exp (-a * T.re) * Real.exp (a * d.L)) * M) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hm) hd.le
    rw [Ser.eval_cut]
    calc
      _ ≤ ‖z‖ + ‖∑ a ∈ G.low b, power a T • Ser.coeff G d ℂ a f‖ := norm_sub_le _ _
      _ ≤ Real.exp v * M + ∑ _ ∈ G.low b, D * (Real.exp v * M) :=
        add_le_add hzm' ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm))
      _ = (1 + (G.low b).card * D) * (Real.exp v * M) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (Real.exp_nonneg _) hm)

end Dulac.Algebra
