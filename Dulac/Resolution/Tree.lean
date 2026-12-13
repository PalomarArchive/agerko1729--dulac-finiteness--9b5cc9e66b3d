module

public import Dulac.Resolution.Nilpotent

@[expose] public section

/-!
# Local reduction trees

A tree cuts at regular points or at triangular singularities with a nonzero
diagonal entry. A blow-up has two charts, with a common time exponent and
finitely many singular points. The finite slopes in the first chart and
the origin in the other chart cover the entire exceptional projective line.
-/

namespace Dulac.Resolution

open Set MvPolynomial
open Dulac.Geometry (v2)

noncomputable section

inductive Resolved : Poly → Poly → Prop
  | regular {p q} : (0,0) ∉ zeros p q → Resolved p q
  | elementary {p q} : Inv p q 0 → Resolved p q
  | exchange {p q} : Resolved (flip q) (flip p) → Resolved p q
  | blow {p q} (h : Initial p q) (A : h.Chart) (B : h.swap.Chart) :
      (0,0) ∈ zeros p q → (zeros p q).Finite →
      (∀ a : ℝ, (0, (a : ℂ)) ∈ zeros A.r A.s → Resolved (shift A.r a) (shift A.s a)) →
      Resolved B.r B.s → Resolved p q

variable {p q f g : Poly} {m n : ℕ}

theorem Initial.degree_angular (h : Initial p q) (hp : restriction p = 0) :
    (restriction h.angular).natDegree ≤ h.n := by
  rw [h.restriction_angular]
  by_cases ha : restriction h.P.u = 0
  · simpa [ha] using h.Q.degree.1
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le h.Q.degree.1 ?_)
  rw [Polynomial.natDegree_mul Polynomial.X_ne_zero ha, Polynomial.natDegree_X]
  have := h.P.lower_degree hp ha
  omega

/-- A nonzero polynomial of degree at most two with a root at zero
cannot have a double root at any other point. -/
theorem shift_small_one (p : Poly) (hp : restriction p ≠ 0) (hd : (restriction p).natDegree ≤ 2)
    (hz : v2 p 0 0 = 0) {a : ℝ} (ha : a ≠ 0) : Small (restriction (shift p a)) 1 := by
  let A := restriction (shift p a)
  have hn : A ≠ 0 := restriction_shift_ne a hp
  have hdeg : A.natDegree ≤ 2 := by
    rw [show A = _ from restriction_shift p a]
    exact Polynomial.natDegree_comp_le.trans (by simpa using hd)
  have he : A.eval (-(a : ℂ)) = 0 := by simp [A, hz]
  by_contra hh
  have hdiv : Polynomial.X^2 ∣ A := Polynomial.X_pow_dvd_iff.mpr (by
    intro i hi
    by_contra hc
    exact hh ⟨i, by omega, hc⟩)
  obtain ⟨B,hB⟩ := hdiv
  have hb : B ≠ 0 := fun h => hn (by simp [hB,h])
  rw [hB, Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hb,
    Polynomial.natDegree_X_pow] at hdeg
  have hc := Polynomial.eq_C_of_natDegree_eq_zero (show B.natDegree = 0 by omega)
  rw [hB, hc, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at he
  have h₀ := (mul_eq_zero.mp he).resolve_left
    (pow_ne_zero _ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ha)))
  exact hb (by rw [hc, h₀, map_zero])

/-- In the tie case for a vertical nilpotent point, the two
logarithmic coefficients on the new divisor start with opposite slopes. -/
theorem corner {c : ℂ} (hc : c ≠ 0) (hp : p = X 0 * f) (hq : q = X 1 * g)
    (hf : restriction f = Polynomial.X * Polynomial.C c)
    (hg : restriction g = Polynomial.X * Polynomial.C (-c))
    (hZ : (zeros p q).Finite) (hold : Inv (flip q) (flip p) 1) : Resolved p q := by
  by_cases hn : Inv p q 0
  · exact .elementary hn
  have hz : (0,0) ∈ zeros p q := by simp [zeros, hp, hq]
  have f1 : (restriction f).coeff 1 = c := by simp [hf]
  have q2 : (restriction q).coeff 2 = -c := by rw [hq, restrict_y_mul, hg]; simp
  have hi : Inv p q 1 := ⟨f,hp,Or.inl ⟨1,le_rfl,f1.symm ▸ hc⟩⟩
  obtain ⟨h⟩ := exists_initial hZ hz
  have hq0 : v2 h.Q.u 0 0 = 0 := h.Q.swap.horizontal_zero hold.restrict
  have hn2 : h.n = 2 := by
    have ha := hi.order_le h
    have hb := h.pos
    by_contra! hh
    have h1 : h.n = 1 := by omega
    exact h.angular_constant hi hn h1 0 (by simp [Initial.angular, hq0])
  have ha : restriction h.angular ≠ 0 := by
    intro he
    have he' := h.angular_swap_zero he
    rw [h.swap.restriction_angular, sub_eq_zero] at he'
    change restriction h.P.v = Polynomial.X * restriction h.Q.v at he'
    obtain ⟨F,_,hF⟩ := h.P.factor_x h.pos hp
    rw [hF, restrict_y_mul] at he'
    have e := congrArg (Polynomial.eval 0) (mul_left_cancel₀ Polynomial.X_ne_zero he')
    simp only [eval_restriction] at e
    rw [← F.axis_coeff, ← h.Q.axis_coeff, hn2, f1, q2] at e
    exact hc (by linear_combination (1/2 : ℂ) * e)
  have hk : h.power = 1 := by simp [Initial.power, hn2, ha]
  obtain ⟨A⟩ := h.chart_exists
  obtain ⟨B⟩ := h.swap.chart_exists
  refine .blow h A B hz hZ ?_ ?_
  · intro a _
    by_cases ha0 : a = 0
    · subst a
      simp only [shift_zero]
      apply Resolved.exchange
      apply Resolved.elementary
      have ht : Transform (flip (flip p)) (flip (flip q)) 0 1 A.r A.s := by
        simpa [hk] using A.trans
      exact hold.retain ht
    · obtain ⟨hr,hs⟩ := A.invariant ha
      apply Resolved.elementary
      rw [hr, hs]
      refine ⟨shift h.P.u a,v2_ext (by simp),Or.inr ?_⟩
      exact shift_small_one _ ha (hn2 ▸ h.degree_angular hi.restrict)
        (by simp [Initial.angular, hq0]) ha0
  · apply Resolved.exchange
    apply Resolved.elementary
    simpa [hk] using hi.retain B.trans

end
end Dulac.Resolution
