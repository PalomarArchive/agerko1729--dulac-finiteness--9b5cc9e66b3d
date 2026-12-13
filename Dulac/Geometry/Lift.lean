module

public import Dulac.Trajectory
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Homogenization by restriction to the affine chart (§7.1)

We specify a homogeneous lift of degree n by its values off Z = 0.
This lets us choose a common minimal degree for the three coefficients
of the Euler form without a case distinction about the leading radial term.
All the polynomials have real coefficients, but we test identities over ℂ.
-/

namespace Dulac.Geometry

open MvPolynomial Set

abbrev Poly3 := MvPolynomial (Fin 3) ℝ

noncomputable section

def v2 (P : Poly) (x y : ℂ) : ℂ :=
  eval₂ (algebraMap ℝ ℂ) ![x, y] P

def v3 (F : Poly3) (x y z : ℂ) : ℂ :=
  eval₂ (algebraMap ℝ ℂ) ![x, y, z] F

def r3 (F : Poly3) (x y z : ℝ) : ℝ :=
  MvPolynomial.eval ![x, y, z] F

theorem v2_real (P : Poly) (x y : ℝ) : v2 P x y = Dulac.eval P (x, y) := by
  have h : Complex.ofReal ∘ ![x, y] = ![(x : ℂ), (y : ℂ)] := by
    funext i
    fin_cases i <;> rfl
  simpa only [h, v2, v3, r3, Dulac.eval, Complex.coe_algebraMap] using (eval₂_comp (algebraMap ℝ ℂ) ![x, y] P).symm

theorem v3_real (F : Poly3) (x y z : ℝ) : v3 F x y z = r3 F x y z := by
  have h : Complex.ofReal ∘ ![x, y, z] = ![(x : ℂ), (y : ℂ), (z : ℂ)] := by
    funext i
    fin_cases i <;> rfl
  simpa only [h, v2, v3, r3, Dulac.eval, Complex.coe_algebraMap] using (eval₂_comp (algebraMap ℝ ℂ) ![x, y, z] F).symm

theorem v2_ext_zero {P : Poly} (h : ∀ x y, v2 P x y = 0) : P = 0 := by
  apply MvPolynomial.funext
  intro w
  have hw : ![w 0, w 1] = w := by
    funext i
    fin_cases i <;> rfl
  have hz := h (w 0) (w 1)
  rw [v2_real] at hz
  simpa [Dulac.eval, hw] using hz

theorem continuous_v3 {A : Type*} [TopologicalSpace A] {f g h : A → ℂ}
    (F : Poly3) (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun a => v3 F (f a) (g a) (h a)) := by
  induction F using MvPolynomial.induction_on with
  | C r => simp only [v3, eval₂_C]; exact continuous_const
  | add p q hp hq =>
    simp only [v3, eval₂_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [v3, eval₂_mul, eval₂_X]
    fin_cases i
    · exact hp.mul hf
    · exact hp.mul hg
    · exact hp.mul hh

theorem eq_of_off_zero {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ z ≠ 0, f z = g z) (z : ℂ) : f z = g z := by
  have hd := dense_compl_singleton (0 : ℂ)
  exact closure_minimal (show {0}ᶜ ⊆ {z | f z = g z} from h)
    (isClosed_eq hf hg) (hd z)

/-- The affine values and the homogeneous rescaling law off the equator. -/
def Lifts (P : Poly) (n : ℕ) (F : Poly3) : Prop :=
  ∀ x y t : ℂ, t ≠ 0 → v3 F (t*x) (t*y) t = t^n * v2 P x y

variable {F G : Poly3} {P Q : Poly} {m n : ℕ}

theorem Lifts.along (h : Lifts P n F) (x y t : ℂ) :
    v3 F (t*x) (t*y) t = t^n * v2 P x y :=
  eq_of_off_zero
    (continuous_v3 F (continuous_id.mul continuous_const)
      (continuous_id.mul continuous_const) continuous_id)
    ((continuous_id.pow n).mul continuous_const) (h x y) t

theorem Lifts.chart (h : Lifts P n F) (x y z : ℂ) (hz : z ≠ 0) :
    v3 F x y z = z^n * v2 P (x/z) (y/z) := by
  simpa only [mul_div_cancel₀ _ hz] using h (x/z) (y/z) z hz

theorem Lifts.scale (h : Lifts P n F) (t x y z : ℂ) :
    v3 F (t*x) (t*y) (t*z) = t^n * v3 F x y z := by
  refine eq_of_off_zero (f := fun u => v3 F (t*x) (t*y) (t*u))
    (g := fun u => t^n * v3 F x y u)
    (continuous_v3 F continuous_const continuous_const (continuous_const.mul continuous_id))
    (continuous_const.mul (continuous_v3 F continuous_const continuous_const continuous_id)) ?_ z
  intro u hu
  have he := h.along (x/u) (y/u) (t*u)
  simp only [mul_assoc, mul_div_cancel₀ _ hu, mul_pow] at he
  rw [he, h.chart x y u hu]

theorem Lifts.raise (h : Lifts P n F) (k : ℕ) :
    Lifts P (n+k) (F * X 2 ^ k) := by
  intro x y t ht
  simp only [v3, eval₂_mul, eval₂_pow, eval₂_X]
  change v3 F (t*x) (t*y) t * t^k = _
  rw [h x y t ht, pow_add, mul_right_comm]

theorem Lifts.extend (h : Lifts P n F) (hm : n ≤ m) : ∃ G, Lifts P m G :=
  ⟨F * X 2 ^ (m-n), by simpa [Nat.add_sub_of_le hm] using h.raise (m-n)⟩

theorem exists_lift (P : Poly) : ∃ n F, Lifts P n F := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    exact ⟨0, C a, by simp [Lifts, v2, v3]⟩
  | add p q hp hq =>
    obtain ⟨m, F, hF⟩ := hp
    obtain ⟨n, G, hG⟩ := hq
    obtain ⟨F', hF'⟩ := hF.extend (le_max_left m n)
    obtain ⟨G', hG'⟩ := hG.extend (le_max_right m n)
    refine ⟨max m n, F' + G', ?_⟩
    intro x y t ht
    simp only [v3, v2, eval₂_add, mul_add]
    exact congrArg₂ (· + ·) (hF' x y t ht) (hG' x y t ht)
  | mul_X p i hp =>
    obtain ⟨n, F, hF⟩ := hp
    refine ⟨n+1, F * X i.castSucc, ?_⟩
    intro x y t ht
    simp only [v3, v2, eval₂_mul, eval₂_X, pow_succ]
    have he := hF x y t ht
    unfold v3 v2 at he
    rw [he]
    fin_cases i <;> simp <;> ring

end
end Dulac.Geometry
