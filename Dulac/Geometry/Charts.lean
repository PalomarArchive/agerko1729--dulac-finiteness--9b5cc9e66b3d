module

public import Dulac.Geometry.Hemisphere

@[expose] public section

/-!
# All six hemispheres (Proposition 7.5(ii)–(iv))

Coordinates are cyclically ordered to preserve the orientation. Thus in
the Y-chart the planar coordinates are (Z/Y, X/Y). Every generator here
has a finite complex zero set, also in charts through the equator.
-/

namespace Dulac.Geometry

open Set Function

inductive Axis | x | y | z

def Axis.turn {A : Type*} : Axis → A × A × A → A × A × A
  | .x, v => (v.2.1, v.2.2, v.1)
  | .y, v => (v.2.2, v.1, v.2.1)
  | .z, v => v

def Axis.rev : Axis → Axis
  | .x => .y
  | .y => .x
  | .z => .z

variable {A : Type*}

@[simp] theorem Axis.turn_rev (k : Axis) (v : A × A × A) :
    k.turn (k.rev.turn v) = v := by cases k <;> rfl

@[simp] theorem Axis.rev_turn (k : Axis) (v : A × A × A) :
    k.rev.turn (k.turn v) = v := by cases k <;> rfl

theorem Axis.turn_dot (k : Axis) (v u : Space) :
    dot (k.turn v) (k.turn u) = dot v u := by
  cases k <;> simp only [turn, dot] <;> ring

theorem Axis.turn_cross (k : Axis) (v u : Space) :
    k.turn (cross v u) = cross (k.turn v) (k.turn u) := by cases k <;> rfl

theorem Axis.turn_smul (k : Axis) (r : ℝ) (v : Space) :
    k.turn (r • v) = r • k.turn v := by cases k <;> rfl

theorem Axis.turn_sphere (k : Axis) {v : Space} (hv : v ∈ sphere) : k.turn v ∈ sphere :=
  (k.turn_dot v v).trans hv

theorem Axis.turn_deriv (k : Axis) {γ : ℝ → Space} {u : Space} {t : ℝ}
    (h : HasDerivAt γ u t) : HasDerivAt (k.turn ∘ γ) (k.turn u) t := by
  obtain ⟨hx, hy, hz⟩ := deriv_components h
  cases k
  · exact hy.prodMk (hz.prodMk hx)
  · exact hz.prodMk (hx.prodMk hy)
  · exact h

theorem sphere_covered {v : Space} (hv : v ∈ sphere) : ∃ k : Axis, (k.turn v).2.2 ≠ 0 := by
  by_contra! h
  have hx : v.1 = 0 := h .x
  have hy : v.2.1 = 0 := h .y
  have hz : v.2.2 = 0 := h .z
  simp [sphere, dot, hx, hy, hz] at hv

noncomputable section

def Axis.sectionPoint [One A] (k : Axis) (p : A × A) : A × A × A :=
  k.rev.turn (p.1, p.2, 1)

theorem Axis.sectionPoint_injective [One A] (k : Axis) :
    Injective (k.sectionPoint (A := A)) := by
  refine LeftInverse.injective (g := fun v => ((k.turn v).1, (k.turn v).2.1)) ?_
  intro p
  simp [sectionPoint]

def vector (v : A × A × A) : Fin 3 → A := ![v.1,v.2.1,v.2.2]

def Axis.restrictPoly (k : Axis) (F : Poly3) : Poly :=
  MvPolynomial.eval₂ MvPolynomial.C
    (vector (k.sectionPoint (MvPolynomial.X 0, MvPolynomial.X 1))) F

def cvalue (F : Poly3) (v : CSpace) := v3 F v.1 v.2.1 v.2.2

theorem Axis.restrict_complex (k : Axis) (F : Poly3) (x y : ℂ) :
    v2 (k.restrictPoly F) x y = cvalue F (k.sectionPoint (x,y)) := by
  unfold v2 restrictPoly cvalue v3
  rw [← MvPolynomial.eval₂_assoc]
  congr 1
  funext i
  cases k <;> fin_cases i <;> simp [vector, sectionPoint, rev, turn]

theorem Axis.restrict_real (k : Axis) (F : Poly3) (p : Plane) :
    eval (k.restrictPoly F) p = rvalue F (k.sectionPoint p) := by
  have h := k.restrict_complex F p.1 p.2
  rw [v2_real] at h
  have he : k.sectionPoint ((p.1 : ℂ), (p.2 : ℂ)) = complexify (k.sectionPoint p) := by
    cases k <;> simp [sectionPoint, turn, rev, complexify]
  rw [he] at h
  unfold cvalue complexify at h
  rw [v3_real] at h
  exact Complex.ofReal_injective h

variable {P Q : Poly}

def Form.generator (w : Form P Q) (k : Axis) : Poly × Poly :=
  let α := k.turn (w.a, w.b, w.c)
  (-k.restrictPoly α.2.1, k.restrictPoly α.1)

theorem Form.generator_real (w : Form P Q) (k : Axis) (p : Plane) :
    field (w.generator k).1 (w.generator k).2 p =
      (-(k.turn (w.theta (k.sectionPoint p))).2.1, (k.turn (w.theta (k.sectionPoint p))).1) := by
  have hn (F : Poly) : eval (-F) p = -eval F p := by simp [eval]
  simp only [field, generator, hn, k.restrict_real]
  cases k <;> rfl

theorem Form.jac_turn (w : Form P Q) (k : Axis) {v : Space}
    (hs : v ∈ sphere) (hz : (k.turn v).2.2 ≠ 0) :
    jac (k.turn v) (k.turn (w.velocity v)) = rate w.degree (k.turn v).2.2 •
      field (w.generator k).1 (w.generator k).2 (proj (k.turn v)) := by
  let z := (k.turn v).2.2
  let p := proj (k.turn v)
  have h : z • k.sectionPoint p = v := by
    change z • k.rev.turn (affine (proj (k.turn v))) = v
    rw [← k.rev.turn_smul, scale_affine hz, k.rev_turn]
  have he := w.theta_scale z (k.sectionPoint p)
  rw [h] at he
  rw [velocity, k.turn_cross, jac_cross (k.turn_sphere hs)
    ((k.turn_dot _ _).trans (w.orthogonal v)), he, k.turn_smul, w.generator_real]
  simp [z, p, rate, div_mul_eq_mul_div, neg_div]

theorem Form.deriv_chart (w : Form P Q) (k : Axis) {γ : ℝ → Space} {t : ℝ}
    (h : HasDerivAt γ (w.velocity (γ t)) t) (hs : γ t ∈ sphere) (hz : (k.turn (γ t)).2.2 ≠ 0) :
    HasDerivAt (proj ∘ k.turn ∘ γ)
      (rate w.degree (k.turn (γ t)).2.2 •
        field (w.generator k).1 (w.generator k).2 (proj (k.turn (γ t)))) t := by
  rw [← w.jac_turn k hs hz]
  exact proj_deriv (k.turn_deriv h) hz

/-- The two polynomial coefficients in every chart have finitely many common
complex zeros. The third coefficient vanishes there by the Euler identity. -/
theorem Form.finite_generator_zeros (w : Form P Q) (h : IsRelPrime P Q) (k : Axis) :
    {p : ℂ × ℂ | v2 (w.generator k).1 p.1 p.2 = 0 ∧
                 v2 (w.generator k).2 p.1 p.2 = 0}.Finite := by
  let N : CSpace → ℂ := fun v => (k.turn v).2.2
  have hn : ∀ t u, N (cscale t u) = t^1 * N u := by
    intro t u
    cases k <;> simp [N, Axis.turn, cscale]
  have hf := w.finite_normalized h N (by decide : 1 ≠ 0) hn
  refine (hf.preimage k.sectionPoint_injective.injOn).subset ?_
  rintro ⟨x, y⟩ ⟨ha, hb⟩
  refine ⟨?_, by simp [N, Axis.sectionPoint]⟩
  simp only [generator, v2_neg, neg_eq_zero, Axis.restrict_complex] at ha hb
  have he := w.euler (k.sectionPoint (x,y)).1 (k.sectionPoint (x,y)).2.1
    (k.sectionPoint (x,y)).2.2
  cases k <;> simp only [Axis.turn, Axis.rev, Axis.sectionPoint, cvalue] at ha hb he ⊢ <;>
    simp [singular, ha, hb] at he ⊢ <;> exact he

end
end Dulac.Geometry
