module

public import Dulac.Recovery.ExactDivision

@[expose] public section

/-!
# Multiplicativity of recovery

The coefficient of the product is a finite convolution. Uniform limits are
taken in the Banach-algebra norm, without assuming absolute convergence of
the formal expansions.
-/

noncomputable section

open scoped BoundedContinuousFunction

namespace Dulac.Recovery.Ser

variable {G : Grid} {d : Core}

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma point_ext {f g : Ser G d E} (h : ∀ T, point G d E T f = point G d E T g) :
    f = g := by ext T; exact h T

/-- Dense generation by single terms. -/
lemma term_induction {P : Ser G d E → Prop} (hc : IsClosed {f | P f})
    (h0 : P 0) (hadd : ∀ f g, P f → P g → P (f+g))
    (hp : ∀ a (ha : a ∈ G.points) v, P (term E d ha v)) (f : Ser G d E) : P f := by
  classical
  refine (dense G d E).induction_on f hc ?_
  intro p
  let v := fun a ↦ if ha : a ∈ G.points then term E d ha (p.val a) else 0
  have he : fromPoly G d E p = ∑ a ∈ p.val.support, v a := by
    apply point_ext
    intro T
    rw [point_fromPoly, eval_eq_sum, map_sum]
    exact Finset.sum_congr rfl fun a ha ↦ by simp [v,p.property ha]
  rw [he]
  have hv (a : ℝ) : P (v a) := by
    unfold v
    split
    · apply hp
    · exact h0
  exact Finset.sum_induction _ P hadd h0 (fun a _ ↦ hv a)

end

variable {V : Type*} [NormedRing V] [NormedAlgebra ℂ V]
  (hG : ∀ a ∈ G.points, ∀ b ∈ G.points, a + b ∈ G.points)

lemma mul_term_val {a b : ℝ} (ha : a ∈ G.points) (hb : b ∈ G.points) (u v : V) :
    (term V d ha u).val * (term V d hb v).val =
      (term V d (hG a ha b hb) (u*v)).val := by
  ext T
  change point G d V T (term V d ha u) * point G d V T (term V d hb v) =
    point G d V T (term V d (hG a ha b hb) (u*v))
  simp only [point_term, power_add, smul_mul_smul_comm]

include hG in
theorem mul_mem (f g : Ser G d V) : f.val * g.val ∈ Ser G d V := by
  have hc : IsClosed ((Ser G d V) : Set (d.domain →ᵇ V)) := isClosed_closure
  refine term_induction (P := fun f : Ser G d V ↦ f.val * g.val ∈ Ser G d V)
    (hc.preimage (continuous_subtype_val.mul continuous_const)) (by simp) ?_ ?_ f
  · intro u v hu hv
    simpa only [Submodule.coe_add,add_mul] using (Ser G d V).add_mem hu hv
  · intro a ha u
    refine term_induction (P := fun g : Ser G d V ↦ (term V d ha u).val * g.val ∈ Ser G d V)
      (hc.preimage (continuous_const.mul continuous_subtype_val)) (by simp) ?_ ?_ g
    · intro v w hv hw
      simpa only [Submodule.coe_add,mul_add] using (Ser G d V).add_mem hv hw
    · intro b hb v
      rw [mul_term_val hG]
      exact Subtype.property _

/-- Pointwise product in an additive grid. -/
def product (f g : Ser G d V) : Ser G d V := ⟨f.val * g.val, mul_mem hG f g⟩

@[simp] theorem point_product (T : d.domain) (f g : Ser G d V) :
    point G d V T (product hG f g) = point G d V T f * point G d V T g := rfl

lemma norm_product (f g : Ser G d V) : ‖product hG f g‖ ≤ ‖f‖ * ‖g‖ :=
  norm_mul_le f.val g.val

private lemma continuous_product_left (g : Ser G d V) :
    Continuous (fun f ↦ product hG f g) :=
  (continuous_subtype_val.mul continuous_const).subtype_mk _

private lemma continuous_product_right (f : Ser G d V) :
    Continuous (fun g ↦ product hG f g) :=
  (continuous_const.mul continuous_subtype_val).subtype_mk _

variable [CompleteSpace V]

/-- Algebra homomorphism assertion of Lemma 3.3. The finite sum may
include zero terms where `x-a` is outside the grid. -/
theorem coeff_product (x : ℝ) (f g : Ser G d V) :
    coeff G d V x (product hG f g) =
      ∑ a ∈ G.low (x+1), coeff G d V a f * coeff G d V (x-a) g := by
  let P := fun f g : Ser G d V ↦ coeff G d V x (product hG f g) =
    ∑ a ∈ G.low (x+1), coeff G d V a f * coeff G d V (x-a) g
  refine term_induction (P := fun f ↦ P f g) ?_ ?_ ?_ ?_ f
  · exact isClosed_eq ((coeff G d V x).continuous.comp (continuous_product_left hG g))
      (by fun_prop)
  · have he : product hG 0 g = 0 := point_ext (by simp)
    simp [P,he]
  · intro u v hu hv
    have he : product hG (u+v) g = product hG u g + product hG v g :=
      point_ext (by simp [add_mul])
    unfold P at *
    simp only [he,map_add,add_mul,Finset.sum_add_distrib,hu,hv]
  · intro a ha u
    refine term_induction (P := P (term V d ha u)) ?_ ?_ ?_ ?_ g
    · exact isClosed_eq ((coeff G d V x).continuous.comp (continuous_product_right hG _))
        (by fun_prop)
    · have he : product hG (term V d ha u) 0 = 0 := point_ext (by simp)
      simp [P,he]
    · intro v w hv hw
      have he : product hG (term V d ha u) (v+w) =
          product hG (term V d ha u) v + product hG (term V d ha u) w :=
        point_ext (by simp [mul_add])
      unfold P at *
      simp only [he,map_add,mul_add,Finset.sum_add_distrib,hv,hw]
    · intro b hb v
      have he : product hG (term V d ha u) (term V d hb v) =
          term V d (hG a ha b hb) (u*v) := Subtype.ext (mul_term_val hG ha hb u v)
      unfold P
      rw [he, Finset.sum_eq_single a]
      · by_cases h : x = a+b
        · simp [h]
        · simp [h,show x - a ≠ b by intro h'; apply h; linarith]
      · intro y _ hy; simp [hy]
      · intro hn
        have hne : x-a ≠ b := by
          intro he'
          exact hn (Grid.mem_low.mpr ⟨ha,by linarith [G.nonneg b hb]⟩)
        simp [hne]

end Dulac.Recovery.Ser
