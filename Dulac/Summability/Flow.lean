module

public import Dulac.Summability.Family

@[expose] public section

/-!
# The ramified characteristic

Translation in the inverse-power coordinate preserves both
half-planes. On the shrinking discs one unit of grade pays for
one unit of translation time. The principal logarithm gives one
analytic expression on the union.
-/

noncomputable section

open Filter Topology

namespace Dulac.Summability.Domain

variable (A : Domain)

structure Ray (e : ℂ) : Prop where
  left : 0 ≤ proj A.a e
  right : 0 ≤ proj 1 e
  norm_le : ‖e‖ ≤ 2

def den (e x t : ℂ) := 1 + e * t * x ^ A.k

def root (e x t : ℂ) := Complex.exp (-Complex.log (A.den e x t) / A.k)

def flow (e x t : ℂ) := x * A.root e x t

@[simp] theorem flow_zero (e x : ℂ) : A.flow e x 0 = x := by simp [flow, root, den]

theorem k_ne : (A.k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr A.rank.ne'

theorem root_pow {e x t : ℂ} (hd : A.den e x t ≠ 0) :
    A.root e x t ^ A.k = (A.den e x t)⁻¹ := by
  rw [root, ← Complex.exp_nat_mul, mul_div_cancel₀ _ A.k_ne, Complex.exp_neg, Complex.exp_log hd]

theorem flow_pow {e x t : ℂ} (hd : A.den e x t ≠ 0) :
    A.flow e x t ^ A.k = x ^ A.k / A.den e x t := by
  rw [flow, mul_pow, A.root_pow hd, div_eq_mul_inv]

theorem coord_den {x : ℂ} (hx : x ≠ 0) (e t : ℂ) :
    A.coord x * A.den e x t = A.coord x + e * t := by
  unfold den coord
  field_simp

theorem proj_add (b : ℝ) (u v : ℂ) : proj b (u + v) = proj b u + proj b v := by
  simp only [proj, Complex.add_re, Complex.add_im]
  ring

theorem proj_mul_real (b : ℝ) (u : ℂ) (t : ℝ) : proj b (u * t) = proj b u * t := by
  simp [proj]
  ring

private theorem proj_slit {u v : ℂ} {b : ℝ} (hu : 0 < proj b u) (hv : 0 < proj b (u * v)) :
    v ∈ Complex.slitPlane := by
  by_cases hi : v.im = 0
  · have he : v = (v.re : ℂ) := by apply Complex.ext <;> simp [hi]
    rw [he, proj_mul_real] at hv
    exact Or.inl ((mul_pos_iff_of_pos_left hu).mp hv)
  · exact Or.inr hi

theorem common_flow {e x : ℂ} (he : A.Ray e) (hx : x ∈ A.common) {t : ℝ} (ht : 0 ≤ t) :
    A.den e x t ∈ Complex.slitPlane ∧ A.flow e x t ∈ A.common := by
  have hmul := A.coord_den (A.not_zero hx) e t
  have h (b : ℝ) (hb : 0 ≤ proj b e) (h : A.L < proj b (A.coord x)) :
      A.den e x t ∈ Complex.slitPlane ∧ A.L < proj b (A.coord (A.flow e x t)) := by
    have hs : A.L < proj b (A.coord x * A.den e x t) := by
      rw [hmul, proj_add, proj_mul_real]
      exact h.trans_le (le_add_of_nonneg_right (mul_nonneg hb ht))
    have hd := proj_slit (A.Lpos.trans h) (A.Lpos.trans hs)
    refine ⟨hd, ?_⟩
    rw [coord, A.flow_pow (Complex.slitPlane_ne_zero hd), inv_div, div_eq_mul_inv, mul_comm]
    exact hs
  rcases hx with hx | hx
  · obtain ⟨hd, hh⟩ := h _ he.left hx
    exact ⟨hd, Or.inl hh⟩
  · obtain ⟨hd, hh⟩ := h _ he.right hx
    exact ⟨hd, Or.inr hh⟩

theorem disk_flow {e x : ℂ} (he : A.Ray e) {i j : ℕ} (hx : x ∈ A.disk (i + j + 1))
    {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ j + 1) :
    A.den e x t ∈ Complex.slitPlane ∧ A.flow e x t ∈ A.disk i := by
  let q := e * (t : ℂ) * x ^ A.k
  have hq : ‖q‖ ≤ A.L * ((j : ℝ) + 1) * ‖x‖ ^ A.k := by
    rw [show q = e * (t : ℂ) * x ^ A.k from rfl, norm_mul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg h₀]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (he.norm_le.trans A.large) h₁ h₀ A.Lpos.le)
      (pow_nonneg (norm_nonneg _) _)
  have hn : -q.re ≤ ‖q‖ := by simpa using Complex.re_le_norm (-q)
  have hb : A.L * ((i : ℝ) + 1) * ‖x‖ ^ A.k < (A.den e x t).re := by
    change A.L * ((i : ℝ) + 1) * ‖x‖ ^ A.k < 1 + q.re
    change A.L * (((i + j + 1 : ℕ) : ℝ) + 1) * ‖x‖ ^ A.k < 1 at hx
    push_cast at hx
    linarith
  have hp : 0 < (A.den e x t).re := (mul_nonneg (mul_nonneg A.Lpos.le (by positivity))
    (pow_nonneg (norm_nonneg x) _)).trans_lt hb
  have hd : A.den e x t ∈ Complex.slitPlane := Or.inl hp
  refine ⟨hd, ?_⟩
  change A.L * ((i : ℝ) + 1) * ‖A.flow e x t‖ ^ A.k < 1
  rw [← norm_pow, A.flow_pow (Complex.slitPlane_ne_zero hd), norm_div, norm_pow, ← mul_div_assoc,
    div_lt_one (hp.trans_le (Complex.re_le_norm _))]
  exact hb.trans_le (Complex.re_le_norm _)

theorem dom_flow {e x : ℂ} (he : A.Ray e) {i j : ℕ} (hx : x ∈ A.dom (i + j + 1))
    {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ j + 1) :
    A.den e x t ∈ Complex.slitPlane ∧ A.flow e x t ∈ A.dom i := by
  rcases hx with hx | hx
  · obtain ⟨hd, hh⟩ := A.common_flow he hx h₀
    exact ⟨hd, Or.inl hh⟩
  · obtain ⟨hd, hh⟩ := A.disk_flow he hx h₀ h₁
    exact ⟨hd, Or.inr hh⟩

end Dulac.Summability.Domain
