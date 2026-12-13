module

public import Dulac.Recovery.Injectivity

@[expose] public section

/-!
# Division on smaller winding cores

The strict-gap part of Lemma 3.6. Our cutoff `b` is the first *retained*
exponent (the paper's `β`). The elementary maximum-principle estimate gives
the weaker sufficient condition `κ β ≤ κ' (β - λ)` and requires no
logarithmic change of variables.
-/

noncomputable section

namespace Dulac.Recovery

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Translation of a collected polynomial by minus the division order. -/
def shift (r : ℝ) : (ℝ →₀ E) →ₗ[ℂ] (ℝ →₀ E) :=
  Finsupp.lmapDomain E ℂ (fun a ↦ a - r)

lemma shift_apply (r x : ℝ) (p : ℝ →₀ E) : shift r p x = p (x + r) := by
  have hi : Function.Injective (fun a : ℝ ↦ a - r) := fun _ _ h ↦ sub_left_inj.mp h
  simpa only [shift, Finsupp.lmapDomain_apply, add_sub_cancel_right] using
    Finsupp.mapDomain_apply_of_injective hi p (x + r)

lemma eval_shift (r : ℝ) (T : ℂ) (p : ℝ →₀ E) :
    eval T (shift r p) = power (-r) T • eval T p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, smul_add, hp, hq]
  | single a v =>
    simp only [shift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, eval_single,
      smul_smul, ← power_add, sub_eq_add_neg, add_comm]

/-- Sufficient conditions for division of the strict tail. -/
structure Gap (d e : Core) (b r : ℝ) : Prop where
  nonneg : 0 ≤ r
  lt : r < b
  baseline : d.L ≤ e.L
  angle : d.κ * b ≤ e.κ * (b - r)

namespace Gap

variable {d e : Core} {b r : ℝ} (h : Gap d e b r)

lemma bpos (h : Gap d e b r) : 0 < b := h.nonneg.trans_lt h.lt

lemma nested (h : Gap d e b r) : e.domain ⊆ d.domain := by
  apply d.nested h.baseline
  exact (mul_le_mul_iff_left₀ h.bpos).mp (h.angle.trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ h.nonneg) e.pos.le))

/-- The bound after division, independent of the grid and the coefficient space. -/
def factor (d e : Core) (b r : ℝ) : ℝ :=
  Real.exp (b*d.L - (b-r)*e.L + b*d.κ*(Real.log e.L - Real.log d.L))

lemma exp_bound (h : Gap d e b r) {T : ℂ} (hT : T ∈ e.domain) :
    Real.exp (r*T.re) * Real.exp (-b*d.gain T) ≤ factor d e b r := by
  have hl := Real.log_le_log e.Lpos (hT.1.le.trans (Complex.re_le_norm T))
  have hx := mul_le_mul_of_nonneg_right h.angle (sub_nonneg.mpr hl)
  have hg := mul_nonneg (sub_nonneg.mpr h.lt.le) hT.2.le
  rw [← Real.exp_add, factor, Real.exp_le_exp]
  unfold Core.gain at hg ⊢
  linarith

end Gap

namespace Ser

variable [CompleteSpace E] {G H : Grid} {d e : Core} {b r : ℝ}

/-- Pointwise form of (3.15), with a sharper bound obtained from the
maximum principle. -/
theorem norm_divided_tail (h : Gap d e b r) (T : e.domain) (f : Ser G d E) :
    ‖power (-r) T.val • point G d E ⟨T.val, h.nested T.property⟩ (tail G d E b f)‖ ≤
      Gap.factor d e b r * ‖tail G d E b f‖ := by
  rw [norm_smul, norm_power, neg_neg]
  refine (mul_le_mul_of_nonneg_left (decay_tail h.bpos.le _ f) (Real.exp_nonneg _)).trans ?_
  rw [mul_comm ‖tail G d E b f‖, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.exp_bound T.property) (norm_nonneg _)

variable (d E) (hg : ∀ a ∈ G.points, b ≤ a → a - r ∈ H.points)

def shiftTail : Poly G E →ₗ[ℂ] Poly H E :=
  ((shift r).comp ((Poly G E).subtype.comp
    (LinearMap.id - (cut G d E b).comp (fromPoly G d E)))).codRestrict _ fun p ↦ by
    intro x hx
    have hn : shift r (p - cut G d E b (fromPoly G d E p)).val x ≠ 0 :=
      Finsupp.mem_support_iff.mp hx
    rw [shift_apply] at hn
    have hx' : b ≤ x+r := by
      by_contra! h
      exact hn (by simp [cut_apply, h])
    have hm := (p - cut G d E b (fromPoly G d E p)).property (Finsupp.mem_support_iff.mpr hn)
    simpa using hg (x+r) hm hx'

variable {d E}

private lemma shiftTail_val (p : Poly G E) :
    (shiftTail E d hg p).val = shift r (p - cut G d E b (fromPoly G d E p)).val := rfl

private lemma shiftTail_bound (h : Gap d e b r) :
    ∃ C, ∀ p : Poly G E, ‖fromPoly H e E (shiftTail E d hg p)‖ ≤ C * ‖fromPoly G d E p‖ := by
  let A := Gap.factor d e b r
  have ha : 0 ≤ A := Real.exp_nonneg _
  refine ⟨A * ‖tail G d E b‖, fun p ↦ ?_⟩
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro T
  change ‖eval T.val (shiftTail E d hg p).val‖ ≤ _
  rw [shiftTail_val, eval_shift, mul_assoc]
  have hh := norm_divided_tail h T (fromPoly G d E p)
  have hh' := hh.trans (mul_le_mul_of_nonneg_left
    ((tail G d E b).le_opNorm (fromPoly G d E p)) ha)
  rwa [tail_fromPoly, point_fromPoly] at hh'

variable (E) (h : Gap d e b r)

/-- Division of the high powers, extended to the pure-power closure. -/
def divideTail (_h : Gap d e b r) : Ser G d E →L[ℂ] Ser H e E :=
  ((fromPoly H e E).comp (shiftTail E d hg)).extendOfNorm (fromPoly G d E)

variable {E}

private lemma divideTail_fromPoly (p : Poly G E) :
    divideTail E hg h (fromPoly G d E p) = fromPoly H e E (shiftTail E d hg p) :=
  LinearMap.extendOfNorm_eq (dense G d E) (shiftTail_bound hg h) p

theorem point_divideTail (T : e.domain) (f : Ser G d E) :
    point H e E T (divideTail E hg h f) =
      power (-r) T.val • point G d E ⟨T.val, h.nested T.property⟩ (tail G d E b f) := by
  refine (dense G d E).induction_on f (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro p
  rw [divideTail_fromPoly, tail_fromPoly, point_fromPoly, point_fromPoly, shiftTail_val, eval_shift]

theorem coeff_divideTail (a : ℝ) (f : Ser G d E) :
    coeff H e E a (divideTail E hg h f) = coeff G d E (a+r) (tail G d E b f) := by
  refine (dense G d E).induction_on f (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro p
  rw [divideTail_fromPoly, tail_fromPoly, coeff_fromPoly, coeff_fromPoly, shiftTail_val, shift_apply]

theorem norm_divideTail (f : Ser G d E) :
    ‖divideTail E hg h f‖ ≤ Gap.factor d e b r * ‖tail G d E b f‖ := by
  apply (BoundedContinuousFunction.norm_le
    (mul_nonneg (show 0 ≤ Gap.factor d e b r from Real.exp_nonneg _) (norm_nonneg _))).mpr
  intro T
  change ‖point H e E T (divideTail E hg h f)‖ ≤ _
  rw [point_divideTail]
  exact norm_divided_tail h T f

end Ser
end Dulac.Recovery
