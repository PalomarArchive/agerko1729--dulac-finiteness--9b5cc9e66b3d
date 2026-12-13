module

public import Dulac.Resolution.Multiplicity
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree

@[expose] public section

/-! # The order-one nilpotent point on an invariant line -/

namespace Dulac.Resolution

open MvPolynomial
open Dulac.Geometry (v2 eq_of_off_zero)

noncomputable section

variable {p q f : Poly} {m n : ℕ}

theorem Parts.axis_coeff (h : Parts p n) : (restriction p).coeff n = v2 h.v 0 0 := by
  rw [h.vertical_axis, Polynomial.coeff_X_pow_mul']
  simp [Polynomial.coeff_zero_eq_eval_zero]

theorem singular_terms (hp : p = X 0 * f) (hn : ¬ Inv p q 0) :
    v2 f 0 0 = 0 ∧ (restriction q).coeff 1 = 0 := by
  constructor
  · by_contra he
    exact hn ⟨f,hp,Or.inl (small_zero.mpr (by simpa using he))⟩
  · by_contra he
    exact hn ⟨f,hp,Or.inr ⟨1, by decide, he⟩⟩

namespace Initial

variable (h : Initial p q)

theorem invariant_one (hinv : Inv p q m) (hn : ¬ Inv p q 0) (h1 : h.n = 1) :
    ∃ c : ℂ, c ≠ 0 ∧
      (∀ y, v2 h.P.u 0 y = 0) ∧ (∀ y, v2 h.P.v 0 y = 0) ∧
      (∀ y, v2 h.Q.u 0 y = c) ∧ (∀ y, v2 h.Q.v 0 y = y*c) := by
  obtain ⟨f,hp,_⟩ := hinv
  obtain ⟨hf,hq⟩ := singular_terms hp hn
  obtain ⟨F,hf',_⟩ := h.P.factor_x h.pos hp
  have ha : ∀ y, v2 h.P.u 0 y = 0 := by
    intro y
    have he := F.horizontal 0 y
    simpa [← hf', h1, hf] using he.symm
  have hv : v2 h.Q.v 0 0 = 0 := by
    rw [← h.Q.axis_coeff, h1, hq]
  obtain ⟨y, hy⟩ := h.active
  have hu : v2 h.Q.u 0 y ≠ 0 := hy.resolve_left (not_not.mpr (ha y))
  have hU : restriction h.Q.u ≠ 0 := fun he => hu (restriction_zero.mp he y)
  have hdeg : (restriction h.Q.u).natDegree = 0 := by
    have hd := h.Q.degree.1
    have he : (restriction h.Q.u).natDegree ≠ h.n := fun e => h.Q.degree.2 hU e hv
    omega
  let c := (restriction h.Q.u).coeff 0
  have hc : ∀ t, v2 h.Q.u 0 t = c := by
    intro t
    rw [← eval_restriction, Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.eval_C]
  refine ⟨c, (hc y) ▸ hu, ha, h.P.flip_zero ha, hc, ?_⟩
  intro t
  by_cases ht : t = 0
  · simp [ht, hv]
  · simpa [Parts.swap, hc, h1] using h.Q.swap.change_chart 0 t ht

theorem angular_constant (hinv : Inv p q m) (hn : ¬ Inv p q 0) (h1 : h.n = 1) :
    ∀ y, v2 h.angular 0 y ≠ 0 := by
  obtain ⟨c,hc,hu,_,hv,_⟩ := h.invariant_one hinv hn h1
  simp [angular, hu, hv, hc]

/-- In vertical coordinates, both axes are invariant. Their logarithmic
coefficients restricted to the new exceptional axis have opposite slopes. -/
theorem vertical_one (hinv : Inv p q m) (hn : ¬ Inv p q 0) (h1 : h.n = 1)
    (L : h.swap.Chart) :
    ∃ (f g : Poly) (c : ℂ), c ≠ 0 ∧ L.r = X 0 * f ∧ L.s = X 1 * g ∧
      restriction f = Polynomial.X * Polynomial.C c ∧
      restriction g = Polynomial.X * Polynomial.C (-c) := by
  have hA : restriction h.angular ≠ 0 := fun e =>
    h.angular_constant hinv hn h1 0 (restriction_zero.mp e 0)
  obtain ⟨hr,hs⟩ := L.invariant (mt h.angular_swap_iff.mp hA)
  obtain ⟨c,hc,_,hp,_,hq⟩ := h.invariant_one hinv hn h1
  obtain ⟨a,ha,_⟩ := hinv
  obtain ⟨g,hg,_⟩ := L.trans.retain ha
  refine ⟨h.Q.v,g,c,hc,hr,hg,Polynomial.funext (by
    intro y; rw [eval_restriction, hq, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]),?_⟩
  apply Polynomial.funext
  intro t
  simp only [eval_restriction, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  refine eq_of_off_zero (f := v2 g 0) (g := fun t => t*(-c))
    (continuous_v2 g continuous_const continuous_id) (continuous_id.mul continuous_const) ?_ t
  intro u hu
  apply mul_left_cancel₀ hu
  have he := congrArg (fun p => v2 p 0 u) (hg.symm.trans hs)
  change v2 (X 1*g) 0 u = v2 (h.P.v - X 1*h.Q.v) 0 u at he
  simpa [hp, hq] using he

end Initial
end
end Dulac.Resolution
