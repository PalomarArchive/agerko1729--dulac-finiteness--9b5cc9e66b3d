module

public import Dulac.Geometry.Form
public import Dulac.AffineZeros
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-!
# Finitely many projective singularities (Lemma 7.2)

Every zero of the complexified Euler form is on one of finitely many lines
through the origin. This proves finiteness on each coordinate chart and on
the real sphere. We work with representatives to avoid choosing a topology
on complex projective space.
-/

namespace Dulac.Geometry

open Set

noncomputable section

abbrev CSpace := ℂ × ℂ × ℂ

def cscale (t : ℂ) (v : CSpace) : CSpace := (t*v.1, t*v.2.1, t*v.2.2)

variable {P Q : Poly} {F : Poly3} {n : ℕ}

def Form.singular (w : Form P Q) (v : CSpace) : Prop :=
  v3 w.a v.1 v.2.1 v.2.2 = 0 ∧ v3 w.b v.1 v.2.1 v.2.2 = 0 ∧ v3 w.c v.1 v.2.1 v.2.2 = 0

theorem Form.singular_scale (w : Form P Q) {v : CSpace} (hv : w.singular v) (t : ℂ) :
    w.singular (cscale t v) := by
  simp [singular, cscale, w.ha.scale, w.hb.scale, w.hc.scale, hv.1, hv.2.1, hv.2.2]

/-- Restrict a ternary polynomial to the line (1, y, 0). -/
theorem univariate_restriction (F : Poly3) :
    ∃ G : Polynomial ℂ, ∀ y, G.eval y = v3 F 1 y 0 := by
  induction F using MvPolynomial.induction_on with
  | C r => exact ⟨Polynomial.C (r : ℂ), by simp [v3]⟩
  | add p q hp hq =>
    obtain ⟨A, hA⟩ := hp
    obtain ⟨B, hB⟩ := hq
    exact ⟨A+B, by simp [hA, hB, v3]⟩
  | mul_X p i hp =>
    obtain ⟨A, hA⟩ := hp
    fin_cases i
    · exact ⟨A, by simp [hA, v3]⟩
    · exact ⟨A * Polynomial.X, by simp [hA, v3]⟩
    · exact ⟨0, by simp [v3]⟩

theorem Lifts.finite_directions (h : Lifts P n F) {x y : ℂ} (hF : v3 F x y 0 ≠ 0) :
    {u : ℂ | v3 F 1 u 0 = 0}.Finite := by
  obtain ⟨G, hG⟩ := univariate_restriction F
  have hn : G ≠ 0 := by
    intro he
    apply hF
    refine eq_of_off_zero (f := fun a => v3 F a y 0) (g := fun _ => 0)
      (continuous_v3 F continuous_id continuous_const continuous_const) continuous_const ?_ x
    intro a ha
    have hh := h.scale a 1 (y/a) 0
    simpa [mul_div_cancel₀ _ ha, ← hG, he] using hh
  exact (Polynomial.finite_setOfPred_isRoot hn).subset (fun u hu => (hG u).trans hu)

theorem Form.finite_directions (w : Form P Q) :
    {u : ℂ | w.singular (1, u, 0)}.Finite := by
  obtain ⟨x, y, h | h | h⟩ := w.atInfinity
  · exact (w.ha.finite_directions h).subset fun _ hu => hu.1
  · exact (w.hb.finite_directions h).subset fun _ hu => hu.2.1
  · exact (w.hc.finite_directions h).subset fun _ hu => hu.2.2

theorem Form.finite_lines (w : Form P Q) (h : IsRelPrime P Q) :
    ∃ S : Set CSpace, S.Finite ∧ ∀ v, w.singular v → ∃ u ∈ S, ∃ t, v = cscale t u := by
  let A := {p : ℂ × ℂ | v2 P p.1 p.2 = 0 ∧ v2 Q p.1 p.2 = 0}
  let B := {u : ℂ | w.singular (1, u, 0)}
  let i : ℂ × ℂ → CSpace := fun p => (p.1, p.2, 1)
  let j : ℂ → CSpace := fun u => (1, u, 0)
  have hA : A.Finite := finite_affine_zeros_over (A := ℂ) h
  refine ⟨insert (0, 1, 0) (i '' A ∪ j '' B),
    ((hA.image i).union (w.finite_directions.image j)).insert _, ?_⟩
  rintro ⟨x, y, z⟩ hv
  by_cases hz : z = 0
  · subst z
    by_cases hx : x = 0
    · subst x
      exact ⟨(0, 1, 0), mem_insert _ _, y, by simp [cscale]⟩
    · have hb : y/x ∈ B := by
        change w.singular (1, y/x, 0)
        simpa [cscale, div_eq_inv_mul, hx] using w.singular_scale hv x⁻¹
      exact ⟨j (y/x), mem_insert_of_mem _ (Or.inr ⟨y/x, hb, rfl⟩), x,
        by simp [cscale, j, mul_div_cancel₀ _ hx]⟩
  · have ha : (x/z, y/z) ∈ A := by
      change v2 P (x/z) (y/z) = 0 ∧ v2 Q (x/z) (y/z) = 0
      have hq : v3 w.a x y z = 0 := hv.1
      have hp : v3 w.b x y z = 0 := hv.2.1
      rw [w.ha.chart _ _ _ hz] at hq
      rw [w.hb.chart _ _ _ hz, v2_neg] at hp
      exact ⟨neg_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ hz)),
        (mul_eq_zero.mp hq).resolve_left (pow_ne_zero _ hz)⟩
    exact ⟨i (x/z, y/z), mem_insert_of_mem _ (Or.inl ⟨(x/z, y/z), ha, rfl⟩), z,
      by simp [cscale, i, mul_div_cancel₀ _ hz]⟩

theorem finite_normalizers {d : ℕ} (hd : d ≠ 0) (a : ℂ) :
    {t : ℂ | t^d * a = 1}.Finite := by
  let p := Polynomial.X ^ d * Polynomial.C a - 1
  have hp : p ≠ 0 := by
    intro h
    have he := congrArg (Polynomial.eval 0) h
    simp [p, hd] at he
  refine (Polynomial.finite_setOfPred_isRoot hp).subset ?_
  intro t ht
  change p.eval t = 0
  simp only [p, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, show t^d * a = 1 from ht,
    sub_self]

/-- Includes each of the three affine charts (d = 1) and the complex
quadric containing the real unit sphere (d = 2). -/
theorem Form.finite_normalized (w : Form P Q) (h : IsRelPrime P Q)
    (N : CSpace → ℂ) {d : ℕ} (hd : d ≠ 0)
    (hN : ∀ t u, N (cscale t u) = t^d * N u) :
    {v | w.singular v ∧ N v = 1}.Finite := by
  obtain ⟨S, hS, hs⟩ := w.finite_lines h
  let K := fun u => (fun t => cscale t u) '' {t | t^d * N u = 1}
  have hf : (⋃ u ∈ S, K u).Finite := hS.biUnion fun u _ =>
    (finite_normalizers hd (N u)).image _
  refine hf.subset ?_
  rintro v ⟨hv, he⟩
  obtain ⟨u, hu, t, rfl⟩ := hs v hv
  exact mem_iUnion₂.mpr ⟨u, hu, t, (hN t u).symm.trans he, rfl⟩

end
end Dulac.Geometry
