module

public import Dulac.Resolution.Elimination
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

/-!
# A directional chart of a point blow-up (§7.3)

Use (u,v) ↦ (u,u(v+a)) to place the slope a at the origin of the new
chart. The two polynomial identities incorporate both the differential
of blow-down and the removal of the exceptional factor. They also
give a descent of the local elimination bound in the retained direction.
-/

namespace Dulac.Resolution

open Set MvPolynomial Function
open Dulac.Geometry (v2 v2_real)

noncomputable section

def pull (a : ℝ) : Poly →+* Poly :=
  eval₂Hom C ![X 0, X 0 * (X 1 + C a)]

@[simp] theorem pull_X (a : ℝ) : pull a (X 0) = X 0 := by simp [pull]

@[simp] theorem v2_pull (p : Poly) (a : ℝ) (x y : ℂ) :
    v2 (pull a p) x y = v2 p x (x * (y+a)) := by
  change v2 (subst p (X 0) (X 0 * (X 1 + C a))) x y = _
  simp

def down (a : ℝ) (u : Plane) : Plane := (u.1, u.1 * (u.2 + a))

/-- The direction and power removed are specified, not part of the proof data. -/
structure Transform (p q : Poly) (a : ℝ) (k : ℕ) (r s : Poly) : Prop where
  first : pull a p = X 0 ^ k * r
  second : pull a q = X 0 ^ k * ((X 1 + C a) * r + X 0 * s)
  primitive : ∃ y, v2 r 0 y ≠ 0 ∨ v2 s 0 y ≠ 0

variable {p q r s : Poly} {a : ℝ} {k n : ℕ}

theorem Transform.complex_eq (h : Transform p q a k r s) (x y : ℂ) :
    v2 p x (x*(y+a)) = x^k * v2 r x y ∧
    v2 q x (x*(y+a)) = x^k * ((y+a) * v2 r x y + x * v2 s x y) := by
  rw [← v2_pull, ← v2_pull, h.first, h.second]
  simp

theorem Transform.real_eq (h : Transform p q a k r s) (u : Plane) :
    eval p (down a u) = u.1^k * eval r u ∧
    eval q (down a u) = u.1^k * ((u.2+a) * eval r u + u.1 * eval s u) := by
  have he := h.complex_eq u.1 u.2
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_pow, v2_real] at he
  exact ⟨Complex.ofReal_injective he.1, Complex.ofReal_injective he.2⟩

theorem Transform.down_deriv (h : Transform p q a k r s) {γ : ℝ → Plane} {t : ℝ}
    (hγ : HasDerivAt γ ((γ t).1^k • field r s (γ t)) t) :
    HasDerivAt (down a ∘ γ) (field p q (down a (γ t))) t := by
  have hx : HasDerivAt (fun t => (γ t).1) ((γ t).1^k * eval r (γ t)) t := by
    simpa [field] using hγ.hasFDerivAt.fst.hasDerivAt
  have hy : HasDerivAt (fun t => (γ t).2) ((γ t).1^k * eval s (γ t)) t := by
    simpa [field] using hγ.hasFDerivAt.snd.hasDerivAt
  obtain ⟨hp, hq⟩ := h.real_eq (γ t)
  unfold field
  rw [hp, hq]
  refine hx.prodMk ((hx.mul (hy.add_const a)).congr_deriv ?_)
  ring

/-- A univariate restriction to the exceptional line. -/
def restriction (p : Poly) : Polynomial ℂ :=
  eval₂ ((Polynomial.C : ℂ →+* Polynomial ℂ).comp (algebraMap ℝ ℂ))
    ![0, Polynomial.X] p

@[simp] theorem eval_restriction (p : Poly) (y : ℂ) :
    (restriction p).eval y = v2 p 0 y := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [restriction]
  | add p q hp hq => simp [restriction] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [restriction] at hp ⊢; exact Or.inl hp

theorem finite_axis {r s : Poly} (h : ∃ y, v2 r 0 y ≠ 0 ∨ v2 s 0 y ≠ 0) :
    {y | (0,y) ∈ zeros r s}.Finite := by
  have hf (F : Poly) {u} (hu : v2 F 0 u ≠ 0) : {y | v2 F 0 y = 0}.Finite := by
    have hn : restriction F ≠ 0 := by
      intro he
      exact hu (by rw [← eval_restriction, he, Polynomial.eval_zero])
    exact (Polynomial.finite_setOfPred_isRoot hn).subset fun y hy =>
      (eval_restriction _ _).trans hy
  obtain ⟨u, hu | hu⟩ := h
  · exact (hf _ hu).subset fun _ hy => hy.1
  · exact (hf _ hu).subset fun _ hy => hy.2

theorem Transform.finite (h : Transform p q a k r s) (hZ : (zeros p q).Finite) :
    (zeros r s).Finite := by
  let T := fun z : ℂ × ℂ => (z.1, z.2/z.1 - a)
  refine ((hZ.image T).union ((finite_axis h.primitive).image (fun y => (0,y)))).subset ?_
  rintro ⟨x,y⟩ hz
  by_cases hx : x = 0
  · subst x
    exact Or.inr ⟨y, hz, rfl⟩
  · left
    refine ⟨(x,x*(y+a)), ?_, by simp [T, hx]⟩
    obtain ⟨hp, hq⟩ := h.complex_eq x y
    change v2 r x y = 0 ∧ v2 s x y = 0 at hz
    simp [zeros, hp, hq, hz.1, hz.2]

/-- The bound decreases by any j ≤ k, provided n ≥ j. -/
theorem Bound.transform (hb : Bound p q n) (h : Transform p q a k r s)
    {j : ℕ} (hjk : j ≤ k) (hjn : j ≤ n) : Bound r s (n-j) := by
  obtain ⟨b,c,M,hM,he⟩ := hb
  apply_fun pull a at he
  simp only [map_add, map_mul, map_pow, pull_X, h.first, h.second] at he
  refine ⟨X 0 ^ (k-j) * (pull a b + pull a c * (X 1 + C a)),
    X 0 ^ (k-j) * pull a c * X 0, pull a M, by simpa using hM, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero j (X_ne_zero (R := ℝ) (0 : Fin 2)))
  rw [show k = j+(k-j) by omega, show n = j+(n-j) by omega, pow_add, pow_add] at he
  linear_combination he

end
end Dulac.Resolution
