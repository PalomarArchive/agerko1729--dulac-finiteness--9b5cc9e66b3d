module

public import Dulac.Recovery.Expansion

@[expose] public section

/-!
# Recovery on a winding core

Subtract a *fixed finite* group of low terms before passing the maximum
principle estimate to the closure. Sending the cutoff to infinity proves
injectivity when every coefficient vanishes. The argument does not assume
that the series converges.
-/

noncomputable section

namespace Dulac.Recovery.Ser

universe u
variable (G : Grid) (d : Core) (E : Type u)
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def cutMap (b : ℝ) : Ser G d E →ₗ[ℂ] (ℝ →₀ E) :=
  ∑ a ∈ G.low b, (Finsupp.lsingle a).comp (coeff G d E a).toLinearMap

private lemma cutMap_apply (b : ℝ) (f : Ser G d E) (x : ℝ) :
    cutMap G d E b f x = if x ∈ G.low b then coeff G d E x f else 0 := by
  simp [cutMap, Finsupp.single_apply]

/-- The polynomial consisting of all terms strictly below the cutoff. -/
def cut (b : ℝ) : Ser G d E →ₗ[ℂ] Poly G E :=
  (cutMap G d E b).codRestrict _ fun f ↦ by
    intro a ha
    by_contra hn
    exact Finsupp.mem_support_iff.mp ha (by simp [cutMap_apply, hn])

variable {G d E}

lemma cut_apply (b : ℝ) (f : Ser G d E) (x : ℝ) :
    (cut G d E b f).val x = if x < b then coeff G d E x f else 0 := by
  change cutMap G d E b f x = _
  rw [cutMap_apply]
  by_cases h : x ∈ G.points
  · simp [h]
  · simp [h, coeff_outside h f]

lemma eval_cut (b : ℝ) (f : Ser G d E) (T : ℂ) :
    eval T (cut G d E b f).val =
      ∑ a ∈ G.low b, power a T • coeff G d E a f := by
  change eval T (cutMap G d E b f) = _
  simp [cutMap, map_sum]

/-- Uniform boundedness of the finite truncation, independent of both
the baseline `L` and the Banach space. -/
theorem cut_bound (G : Grid) {k b : ℝ} (hk : 0 < k) :
    ∃ C ≥ (0 : ℝ), ∀ (d : Core), d.κ ≤ k →
      ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
      (f : Ser G d V), ‖fromPoly G d V (cut G d V b f)‖ ≤ C * ‖f‖ := by
  obtain ⟨C,hc,h⟩ := coeff_bound.{u} (b := b) hk G
  refine ⟨(G.low b).card * C, by positivity, ?_⟩
  intro d hd V _ _ _ f
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro T
  change ‖eval T.val (cut G d V b f).val‖ ≤ _
  rw [eval_cut]
  calc
    _ ≤ ∑ a ∈ G.low b, ‖power a T.val • coeff G d V a f‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ G.low b, C * ‖f‖ := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨ha',hab⟩ := Grid.mem_low.mp ha
      refine (d.norm_term (G.nonneg _ ha') _ T.property).trans ?_
      rw [neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
      simpa only [mul_assoc, mul_left_comm] using h d hd V f a hab
    _ = _ := by simp [mul_assoc]

variable (G d E)

/-- Subtract all terms below `b` in the supremum norm. -/
def tail (b : ℝ) : Ser G d E →L[ℂ] Ser G d E :=
  ContinuousLinearMap.id ℂ _ -
    ((fromPoly G d E).comp (cut G d E b)).mkContinuousOfExistsBound (by
      obtain ⟨C,_,h⟩ := cut_bound.{u} G (b := b) d.pos
      exact ⟨C,h d le_rfl E⟩)

variable {G d E}

theorem tail_apply (b : ℝ) (f : Ser G d E) :
    tail G d E b f = f - fromPoly G d E (cut G d E b f) := rfl

lemma tail_fromPoly (b : ℝ) (p : Poly G E) :
    tail G d E b (fromPoly G d E p) =
      fromPoly G d E (p - cut G d E b (fromPoly G d E p)) := by
  rw [tail_apply, map_sub]

lemma coeff_tail (b x : ℝ) (f : Ser G d E) :
    coeff G d E x (tail G d E b f) = if x < b then 0 else coeff G d E x f := by
  rw [tail_apply, map_sub, coeff_fromPoly, cut_apply]
  split <;> simp

lemma tail_eq_self {b : ℝ} {f : Ser G d E} (h : ∀ a < b, coeff G d E a f = 0) :
    tail G d E b f = f := by
  have hc : cut G d E b f = 0 := by
    ext a
    rw [cut_apply]
    split <;> simp_all
  simp [tail_apply, hc]

/-- A pointwise estimate for the remainder on the *whole* source core. -/
theorem decay_tail {b : ℝ} (hb : 0 ≤ b) (T : d.domain) (f : Ser G d E) :
    ‖point G d E T (tail G d E b f)‖ ≤
      ‖tail G d E b f‖ * Real.exp (-b * d.gain T.val) := by
  refine (dense G d E).induction_on f (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro p
  rw [tail_fromPoly, point_fromPoly]
  refine d.poly_decay hb ?_ (norm_poly_le _) T.property
  intro a ha
  by_contra! h
  exact Finsupp.mem_support_iff.mp ha (by simp [cut_apply, h])

theorem decay {b : ℝ} (hb : 0 ≤ b) {f : Ser G d E} (h : ∀ a < b, coeff G d E a f = 0)
    (T : d.domain) :
    ‖point G d E T f‖ ≤ ‖f‖ * Real.exp (-b * d.gain T.val) := by
  simpa only [tail_eq_self h] using decay_tail hb T f

/-- Quasianalyticity, Lemma 3.3. -/
theorem eq_zero_of_coeff_eq_zero {f : Ser G d E}
    (h : ∀ a ∈ G.points, coeff G d E a f = 0) : f = 0 := by
  have h' (a : ℝ) : coeff G d E a f = 0 := by
    by_cases ha : a ∈ G.points
    · exact h a ha
    · exact coeff_outside ha f
  ext T
  change point G d E T f = 0
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  have ht : 0 < d.gain T.val := T.property.2
  have hb (x : ℝ) (hx : 0 ≤ x) : ‖point G d E T f‖ ≤ ‖f‖ * Real.exp (-x) := by
    have H := decay (div_nonneg hx ht.le) (fun a _ ↦ h' a) T
    simpa only [neg_mul, div_mul_cancel₀ _ ht.ne'] using H
  have he := (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot).const_mul ‖f‖
  rw [mul_zero] at he
  exact ge_of_tendsto he ((Filter.eventually_ge_atTop 0).mono hb)

/-- Equal collected expansions determine equal functions, even for divergent expansions. -/
theorem coeff_ext {f g : Ser G d E}
    (h : ∀ a ∈ G.points, coeff G d E a f = coeff G d E a g) : f = g := by
  apply sub_eq_zero.mp
  apply eq_zero_of_coeff_eq_zero
  intro a ha
  rw [map_sub, h a ha, sub_self]

end Dulac.Recovery.Ser
