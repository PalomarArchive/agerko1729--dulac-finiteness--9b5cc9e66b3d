module

public import Dulac.Recovery.Estimate
public import Dulac.Recovery.Grid
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section

/-!
# Continuous coefficient functionals on the pure-power closure

Definition 3.2 uses the supremum norm on the entire winding core. The
coefficient maps extend across that closure by the uniform estimate on
polynomials. Completeness is needed in the coefficient space.
-/

noncomputable section

open Set
open scoped BoundedContinuousFunction

namespace Dulac.Recovery

universe u
variable (G : Grid) (d : Core) (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Polynomials with collected exponents in the grid. -/
abbrev Poly := Finsupp.supported E ℂ G.points

/-- Realization as a bounded continuous function on the entire core. -/
def realize : Poly G E →ₗ[ℂ] (d.domain →ᵇ E) where
  toFun p := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun T : d.domain ↦ eval T.val p.val)
    ((differentiable_eval p.val).continuous.comp continuous_subtype_val)
    (∑ a ∈ p.val.support, ‖p.val a‖)
    (fun T ↦ by
      simpa using norm_eval (fun a ha ↦ G.nonneg a (p.property ha))
        (d.Lpos.trans T.property.1).le)
  map_add' p q := by ext T; exact map_add (eval T.val) p.val q.val
  map_smul' r p := by ext T; exact map_smul (eval T.val) r p.val

/-- The Banach space `Ser₀` of Definition 3.2. -/
def Ser : Submodule ℂ (d.domain →ᵇ E) :=
  (realize G d E).range.topologicalClosure

namespace Ser

/-- The dense map used for all coefficient extensions. -/
def fromPoly : Poly G E →ₗ[ℂ] Ser G d E :=
  (realize G d E).codRestrict _ fun p ↦
    (realize G d E).range.le_topologicalClosure ⟨p, rfl⟩

theorem dense : DenseRange (fromPoly G d E) := by
  intro f
  rw [closure_subtype]
  exact closure_mono (by rintro _ ⟨p, rfl⟩; exact ⟨_, ⟨p, rfl⟩, rfl⟩)
    (show f.val ∈ closure (Set.range (realize G d E)) from f.property)

/-- Evaluation on the core. -/
def point (T : d.domain) : Ser G d E →L[ℂ] E :=
  (BoundedContinuousFunction.evalCLM ℂ T).comp (Ser G d E).subtypeL

variable {G d E}

@[simp] lemma point_fromPoly (T : d.domain) (p : Poly G E) :
    point G d E T (fromPoly G d E p) = eval T.val p.val := rfl

lemma norm_point_le (T : d.domain) (f : Ser G d E) :
    ‖point G d E T f‖ ≤ ‖f‖ := f.val.norm_coe_le_norm T

lemma norm_poly_le (p : Poly G E) : ∀ T ∈ d.domain, ‖eval T p.val‖ ≤ ‖fromPoly G d E p‖ :=
  fun T hT ↦ norm_point_le ⟨T,hT⟩ (fromPoly G d E p)

lemma coeff_poly_bound {k b : ℝ} (hk : 0 < k) (G : Grid) :
    ∃ C > (0 : ℝ), ∀ (d : Core), d.κ ≤ k →
      ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V] (p : Poly G V) (a : ℝ), a < b →
      ‖p.val a‖ ≤ (C * Real.exp (a*d.L)) * ‖fromPoly G d V p‖ := by
  obtain ⟨C,hc,h⟩ := low_bound.{u} (b := b) hk (G.low b) (fun a ha ↦
    ⟨G.nonneg a (Grid.mem_low.mp ha).1, (Grid.mem_low.mp ha).2⟩)
  refine ⟨C, hc, ?_⟩
  intro d hd V _ _ p a ha
  by_cases ha' : a ∈ G.points
  · have hp : ∀ x ∈ p.val.support, x ∈ G.low b ∨ b ≤ x := by
      intro x hx
      exact (lt_or_ge x b).imp_left fun hxb ↦ Grid.mem_low.mpr ⟨p.property hx, hxb⟩
    have H := h d hd V p.val hp _ (norm_poly_le p) a (Grid.mem_low.mpr ⟨ha',ha⟩)
    rw [neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at H
    simpa only [mul_left_comm, mul_assoc] using H
  · have hzero : p.val a = 0 := (Finsupp.mem_supported' ℂ _).mp p.property a ha'
    rw [hzero, norm_zero]
    positivity

variable (G d E) [CompleteSpace E]

/-- The continuous linear coefficient functional at a real exponent. -/
def coeff (a : ℝ) : Ser G d E →L[ℂ] E :=
  ((Finsupp.lapply a).comp (Poly G E).subtype).extendOfNorm (fromPoly G d E)

variable {G d E}

@[simp] theorem coeff_fromPoly (a : ℝ) (p : Poly G E) :
    coeff G d E a (fromPoly G d E p) = p.val a := by
  obtain ⟨C,_,hc⟩ := coeff_poly_bound.{u} (b := a+1) d.pos G
  exact LinearMap.extendOfNorm_eq (dense G d E)
    ⟨_, fun q ↦ hc d le_rfl E q a (lt_add_one _)⟩ p

/-- A uniform variant of (3.4) with the individual exponent in the exponential. -/
theorem coeff_bound {k b : ℝ} (hk : 0 < k) (G : Grid) :
    ∃ C > (0 : ℝ), ∀ (d : Core), d.κ ≤ k →
      ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
      (f : Ser G d V) (a : ℝ), a < b →
      ‖coeff G d V a f‖ ≤ (C * Real.exp (a*d.L)) * ‖f‖ := by
  obtain ⟨C,hc,h⟩ := coeff_poly_bound.{u} (b := b) hk G
  exact ⟨C,hc,fun d hd V _ _ _ f a ha ↦
    LinearMap.norm_extendOfNorm_apply_le (dense G d V) _ (fun p ↦ h d hd V p a ha) f⟩

theorem coeff_outside {a : ℝ} (ha : a ∉ G.points) (f : Ser G d E) :
    coeff G d E a f = 0 := by
  refine (dense G d E).induction_on f (isClosed_eq (coeff G d E a).continuous continuous_const) ?_
  intro p
  rw [coeff_fromPoly]
  exact (Finsupp.mem_supported' ℂ _).mp p.property a ha

instance : CompleteSpace (Ser G d E) := by
  have : IsClosed ((Ser G d E) : Set (d.domain →ᵇ E)) := isClosed_closure
  infer_instance

end Ser
end Dulac.Recovery
