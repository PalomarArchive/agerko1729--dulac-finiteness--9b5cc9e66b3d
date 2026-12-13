module

public import Dulac.Recovery.ExactDivision
public import Dulac.Recovery.Presentation

@[expose] public section

/-!
# A radial estimate for each weighted summand

Beyond the summand baseline use the winding-core maximum estimate. Before
that baseline only the summand bound and the finite coefficient bound are
needed. The cost in both regions grows at most polynomially in the index.
-/

noncomputable section

namespace Dulac.Recovery

universe u

lemma Core.exists_radial_bound {k a b : ℝ} (hk : 0 < k) (ha : 0 ≤ a) (hab : a < b) :
    ∃ D > (0 : ℝ), ∀ (d : Core), d.κ ≤ k → ∀ x : ℝ, d.L < x →
      Real.exp (-b * d.gain (x:ℂ)) ≤ D * Real.exp (b*d.L - a*x) := by
  have hb := ha.trans_lt hab
  let c := (b-a)/(b*k)
  have hc : 0 < c := div_pos (sub_pos.mpr hab) (mul_pos hb hk)
  have he : b*k*c = b-a := by dsimp [c]; field_simp
  refine ⟨Real.exp (b*k*(c-1-Real.log c)+b), Real.exp_pos _,fun d hd x hx ↦ ?_⟩
  have ht : 0 < x - d.L := sub_pos.mpr hx
  have hg := mul_le_mul_of_nonneg_left (d.gain_real_lower ht.le hd) hb.le
  rw [add_sub_cancel] at hg
  have hl := Real.log_le_sub_one_of_pos (mul_pos hc (show 0 < 1 + (x - d.L) by linarith))
  rw [Real.log_mul hc.ne' (by positivity)] at hl
  have hm := mul_le_mul_of_nonneg_left hl (mul_pos hb hk).le
  have hj := congrArg (fun y : ℝ ↦ y*(x-d.L)) he
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hab.le d.Lpos.le]

namespace Presentation

variable {G : Grid} {w : Weights} {E : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Subtract the finite polynomial of terms strictly below `b`. -/
def errorTerm (p : Presentation G w E) (b : ℝ) (n : ℕ) (T : ℂ) : E :=
  p.f n T - eval T (Ser.cut G (w.core n) E b (p.restriction n)).val

/-- The gain `a` is any nonnegative exponent strictly below the cutoff `b`. -/
theorem errorTerm_bound (G : Grid) (w : Weights) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ K ≥ (0:ℝ), ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
      (p : Presentation G w V) n (x : ℝ), w.base.L < x →
      ‖p.errorTerm b n x‖ ≤ K * Real.exp (-a*x) * (w.rate^n*p.bound n) := by
  have hb := ha.trans hab.le
  obtain ⟨C,hc,hC⟩ := Ser.coeff_bound.{u} (b := b) w.base.pos G
  obtain ⟨F,hf,hF⟩ := Ser.cut_bound.{u} G (b := b) w.base.pos
  obtain ⟨D,hd,hD⟩ := Core.exists_radial_bound w.base.pos ha hab
  obtain ⟨A,hA,hcost⟩ := w.exp_cost hb
  let K := max ((1+F)*D) (1+(G.low b).card*C)
  have hK : 0 ≤ K := (show 0 ≤ (1+F)*D by positivity).trans (le_max_left _ _)
  refine ⟨K*A,mul_nonneg hK hA.le,fun V _ _ _ p n x hx ↦ ?_⟩
  let d := w.core n
  let f := p.restriction n
  let m := p.bound n
  have hm : 0 ≤ m := p.bound_nonneg n
  have hfm : ‖f‖ ≤ m := p.restriction_le n
  let U := Real.exp (b*d.L - a*x)
  have hU : 0 ≤ U := Real.exp_nonneg _
  have hu : U ≤ (A*w.rate^n)*Real.exp (-a*x) := by
    rw [show U = Real.exp (b*d.L) * Real.exp (-a*x) by
      rw [← Real.exp_add,neg_mul]; rfl]
    exact mul_le_mul_of_nonneg_right (hcost n) (Real.exp_nonneg _)
  suffices h : ‖p.errorTerm b n x‖ ≤ K * (U*m) by
    calc
      _ ≤ K * (U*m) := h
      _ ≤ K * ((A*w.rate^n*Real.exp (-a*x))*m) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu hm) hK
      _ = _ := by dsimp only [m]; ring
  rcases lt_or_ge d.L x with hdx | hdx
  · let T : d.domain := ⟨x, d.real_mem hdx⟩
    have he : p.errorTerm b n x = Ser.point G d V T (Ser.tail G d V b f) := by
      rw [Ser.tail_apply,map_sub,Ser.point_fromPoly]
      exact congrArg (fun y ↦ y - _) (p.onCore n T)
    have ht : ‖Ser.tail G d V b f‖ ≤ (1+F)*m := by
      rw [Ser.tail_apply]
      refine (norm_sub_le _ _).trans ?_
      have hh := (hF d le_rfl V f).trans (mul_le_mul_of_nonneg_left hfm hf)
      linarith
    rw [he]
    calc
      _ ≤ ‖Ser.tail G d V b f‖ * Real.exp (-b*d.gain (x:ℂ)) := Ser.decay_tail hb T f
      _ ≤ ((1+F)*m) * (D*U) :=
        mul_le_mul ht (hD d le_rfl x hdx) (Real.exp_nonneg _) (by positivity)
      _ = ((1+F)*D) * (U*m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hU hm)
  · have hj := mul_le_mul_of_nonneg_right hab.le (w.base.Lpos.trans hx).le
    have hx' : 1 ≤ U := Real.one_le_exp_iff.mpr (sub_nonneg.mpr
      (hj.trans (mul_le_mul_of_nonneg_left hdx hb)))
    have hnorm : ‖p.f n x‖ ≤ U*m :=
      (p.norm_le _ _ (w.common_subset n (w.real_mem_common hx))).trans
        (le_mul_of_one_le_left hm hx')
    have hterm (y : ℝ) (hy : y ∈ G.low b) : ‖power y x • Ser.coeff G d V y f‖ ≤ C*(U*m) := by
      have hyb := (Grid.mem_low.mp hy).2
      have he : Real.exp (-y*x) * Real.exp (y*d.L) ≤ U := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith [mul_le_mul_of_nonneg_right hyb.le (sub_nonneg.mpr hdx)]
      rw [norm_smul,norm_power,Complex.ofReal_re]
      calc
        _ ≤ Real.exp (-y*x) * ((C * Real.exp (y*d.L)) * m) :=
          mul_le_mul_of_nonneg_left ((hC d le_rfl V f y hyb).trans
            (mul_le_mul_of_nonneg_left hfm (by positivity))) (Real.exp_nonneg _)
        _ = C * ((Real.exp (-y*x) * Real.exp (y*d.L))*m) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hm) hc.le
    unfold errorTerm
    rw [Ser.eval_cut]
    calc
      _ ≤ ‖p.f n x‖ + ‖∑ y ∈ G.low b, power y x • Ser.coeff G d V y f‖ := norm_sub_le _ _
      _ ≤ U*m + ∑ _ ∈ G.low b, C*(U*m) :=
        add_le_add hnorm ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm))
      _ = (1 + (G.low b).card*C)*(U*m) := by simp only [Finset.sum_const,nsmul_eq_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hU hm)

end Presentation
end Dulac.Recovery
