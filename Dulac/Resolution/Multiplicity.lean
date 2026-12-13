module

public import Dulac.Resolution.Charts

@[expose] public section

/-!
# Multiplicities relative to a marked direction

When the line x = 0 is invariant, write p = x f. The multiplicity
is bounded by m if f(0,y) has a term through order m, or if q(0,y)
has a term through order m+1. Otherwise we bound the order of p(0,y).
-/

namespace Dulac.Resolution

open MvPolynomial Set
open Dulac.Geometry (v2 eq_of_off_zero)

noncomputable section

def Inv (p q : Poly) (m : ℕ) : Prop :=
  ∃ f : Poly, p = X 0 * f ∧ (Small (restriction f) m ∨ Small (restriction q) (m+1))

variable {p q r s f g : Poly} {n m k : ℕ}

theorem Inv.mono (h : Inv p q m) (le : m ≤ n) : Inv p q n := by
  obtain ⟨f,hf,hr⟩ := h
  exact ⟨f,hf,hr.imp (fun h => h.mono le) (fun h => h.mono (by omega))⟩

@[simp] theorem flip_mul_y (f : Poly) : flip (X 1 * f) = X 0 * flip f :=
  v2_ext (by simp)

@[simp] theorem flip_mul_x (f : Poly) : flip (X 0 * f) = X 1 * flip f :=
  v2_ext (by simp)

theorem divide_other {p : Poly} (h : ∀ x, v2 p x 0 = 0) : ∃ f, p = X 1 * f := by
  obtain ⟨f, hf⟩ := divide_axis (p := flip p) (by simpa)
  exact ⟨flip f, by rw [← flip_mul_x, ← hf, flip_flip]⟩

theorem restrict_x_mul (f : Poly) : restriction (X 0 * f) = 0 := restriction_zero.mpr (by simp)

theorem restrict_y_mul (f : Poly) : restriction (X 1 * f) = Polynomial.X * restriction f :=
  Polynomial.funext (by simp)

theorem Inv.restrict (h : Inv p q m) : restriction p = 0 := by
  obtain ⟨f,rfl,_⟩ := h
  exact restrict_x_mul f

theorem Parts.factor_x (P : Parts p n) (hn : 0 < n) (hp : p = X 0 * f) :
    ∃ F : Parts f (n-1), P.u = F.u ∧ P.v = X 1 * F.v := by
  have hv : ∀ x, v2 P.v x 0 = 0 := by
    intro x
    refine eq_of_off_zero (f := fun t => v2 P.v t 0) (g := fun _ => 0)
      (continuous_v2 _ continuous_id continuous_const) continuous_const ?_ x
    intro t ht
    have he := P.vertical t 0
    simp only [mul_zero, hp, v2_mul, v2_X, zero_mul] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ ht)
  obtain ⟨v, he⟩ := divide_other hv
  have hn' : (X 0 : Poly)^n = X 0 * X 0^(n-1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have hp' : pull 0 f = X 0^(n-1) * P.u := by
    apply mul_left_cancel₀ (X_ne_zero (R := ℝ) (0 : Fin 2))
    calc
      _ = pull 0 p := by rw [hp, map_mul, pull_X]
      _ = _ := by rw [P.hor, hn', mul_assoc]
  have hv' : pull 0 (flip f) = X 0^(n-1) * v := by
    apply mul_left_cancel₀ (mul_ne_zero (X_ne_zero (R := ℝ) (0 : Fin 2)) (X_ne_zero 1))
    calc
      _ = pull 0 (flip p) := by rw [hp, flip_mul_x, map_mul]; simp [pull]
      _ = _ := by rw [P.ver, he, hn']; ring
  exact ⟨⟨P.u,v,hp',hv'⟩,rfl,he⟩

theorem Inv.order_le (hm : Inv p q m) (h : Initial p q) : h.n ≤ m+1 := by
  obtain ⟨f, hf, hg | hg⟩ := hm
  · obtain ⟨F, _⟩ := h.P.factor_x h.pos hf
    have := F.order_le hg
    omega
  · exact h.Q.order_le hg

/-- At the vertical point the old invariant line survives. -/
theorem Transform.retain {k : ℕ} (h : Transform (flip q) (flip p) 0 k r s) (hp : p = X 0 * f) :
    ∃ g, s = X 1 * g ∧
      restriction q = Polynomial.X^k * restriction (flip r) ∧
      Polynomial.X * restriction f = Polynomial.X^k *
        (restriction (flip r) + Polynomial.X * restriction (flip g)) := by
  have hs : ∀ x, v2 s x 0 = 0 := by
    intro x
    refine eq_of_off_zero (f := fun t => v2 s t 0) (g := fun _ => 0)
      (continuous_v2 _ continuous_id continuous_const) continuous_const ?_ x
    intro t ht
    have he := (h.complex_eq t 0).2
    simpa [hp, ht] using he.symm
  obtain ⟨g, hg⟩ := divide_other hs
  refine ⟨g, hg, ?_, ?_⟩
  · apply Polynomial.funext
    intro t
    simpa using (h.complex_eq t 0).1
  · have he : X 0 * pull 0 (flip f) = X 0 ^ k * (r + X 0 * g) := by
      apply mul_left_cancel₀ (X_ne_zero (R := ℝ) (1 : Fin 2))
      have h' := h.second
      rw [hp, flip_mul_x, map_mul, show pull 0 (X 1) = X 0 * X 1 by simp [pull],
        hg, map_zero, add_zero] at h'
      linear_combination h'
    apply Polynomial.funext
    intro t
    simpa using congrArg (fun F => v2 F t 0) he

theorem Small.mul_X (h : Small (restriction f) m) :
    Small (Polynomial.X * restriction f) (m+1) := by
  obtain ⟨j,hj,he⟩ := h
  exact ⟨j+1,by omega,by simpa using he⟩

/-- Positive exceptional powers strictly decrease the bound on the old line. -/
theorem Inv.retain (h : Inv p q m) (ht : Transform (flip q) (flip p) 0 k r s) :
    Inv (flip s) (flip r) (m-k) := by
  obtain ⟨f,hp,hb⟩ := h
  obtain ⟨g,hg,hq,hf⟩ := ht.retain hp
  refine ⟨flip g, by rw [hg, flip_mul_y], ?_⟩
  rcases hb with hb | hb
  · have he := hb.mul_X
    rw [hf] at he
    rcases he.deduct.2.of_add with hr | hr
    · exact .inr (hr.mono (by omega))
    · rw [← pow_one Polynomial.X] at hr
      exact .inl (hr.deduct.2.mono (by omega))
  · rw [hq] at hb
    exact .inr (hb.deduct.2.mono (by omega))

namespace Initial

variable (h : Initial p q) (a : ℝ)

theorem invariant_estimate (hA : restriction h.angular ≠ 0)
    (he : restriction h.P.u ≠ 0 → (restriction h.P.u).natDegree ≤ m)
    (hm : h.n ≤ m+1) : Inv (shift (X 0 * h.P.u) a) (shift h.angular a) m := by
  refine ⟨shift h.P.u a, v2_ext (by simp), ?_⟩
  by_cases hu : restriction h.P.u = 0
  · have ha : restriction h.angular = restriction h.Q.u := by
      simp [h.restriction_angular, hu]
    right
    exact shift_small a hA (by rw [ha]; exact h.Q.degree.1.trans hm)
  · left
    exact shift_small a hu (he hu)

theorem nondicritical_bound (hA : restriction h.angular ≠ 0) :
    Inv (shift (X 0 * h.P.u) a) (shift h.angular a) h.n :=
  h.invariant_estimate a hA (fun _ => h.P.degree.1) (by omega)

theorem nondicritical_inv (hA : restriction h.angular ≠ 0) (hinv : restriction p = 0) :
    Inv (shift (X 0 * h.P.u) a) (shift h.angular a) (h.n-1) := by
  refine h.invariant_estimate a hA ?_ (by omega)
  intro hp
  have := h.P.lower_degree hinv hp
  omega

theorem dicritical_bound (hA : restriction h.angular = 0) :
    Small (restriction (shift h.P.u a)) (h.n-1) := by
  obtain ⟨hp, hd⟩ := h.radial_properties hA
  exact shift_small _ hp (by omega)

end Initial
end
end Dulac.Resolution
