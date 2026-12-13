module

public import Dulac.Uniqueness
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-!
# Exactly one limit cycle of a cubic polynomial field

Run with `lake env lean examples/Circle.lean`. The unit circle
is a periodic orbit. On any periodic orbit the squared radius
has a stationary value, which must be one. Uniqueness of ODE
solutions then identifies the two orbit images.
-/

noncomputable section

namespace Dulac.CircleExample

open Set

def P : Poly := .X 0 * (1 - (.X 0 ^ 2 + .X 1 ^ 2)) - .X 1

def Q : Poly := .X 1 * (1 - (.X 0 ^ 2 + .X 1 ^ 2)) + .X 0

def radiusSq (z : Plane) : ℝ := z.1 ^ 2 + z.2 ^ 2

def circle : Set Plane := {z | radiusSq z = 1}

theorem field_eq (z : Plane) :
    field P Q z = (z.1 * (1 - radiusSq z) - z.2, z.2 * (1 - radiusSq z) + z.1) := by
  simp [field, eval, P, Q, radiusSq]

theorem periodic : IsPeriodicOrbit (field P Q) circle := by
  let γ := fun t : ℝ => (Real.cos t, Real.sin t)
  have h (t : ℝ) : radiusSq (γ t) = 1 := Real.cos_sq_add_sin_sq t
  refine ⟨γ, ?_, ⟨2 * Real.pi, by positivity, ?_⟩, ⟨0, Real.pi, ?_⟩, ?_⟩
  · intro t
    rw [field_eq, h t]
    simpa [γ] using (Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)
  · intro t
    exact Prod.ext (Real.cos_periodic t) (Real.sin_periodic t)
  · norm_num [γ]
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact h t
  intro hz
  let w : ℂ := ⟨z.1, z.2⟩
  have hw : ‖w‖ = 1 := by
    change z.1 ^ 2 + z.2 ^ 2 = 1 at hz
    simp [Complex.norm_def, Complex.normSq_apply, w, ← pow_two, hz]
  refine ⟨w.arg, Prod.ext ?_ ?_⟩
  · simpa [γ, hw] using Complex.norm_mul_cos_arg w
  · simpa [γ, hw] using Complex.norm_mul_sin_arg w

theorem unique {s : Set Plane} (hs : IsPeriodicOrbit (field P Q) s) : s = circle := by
  apply hs.eq_of_meet periodic (contDiff_field P Q).locallyLipschitz
  have hn : ∀ x ∈ s, field P Q x ≠ 0 := fun _ hx => hs.ne_zero (contDiff_field P Q) hx
  obtain ⟨γ, hγ, ⟨T, hT, hp⟩, _, rfl⟩ := hs
  let R := fun t => radiusSq (γ t)
  have hd (t : ℝ) : HasDerivAt R (2 * R t * (1 - R t)) t := by
    have h := (hγ t).hasFDerivAt
    have hh := (h.fst.hasDerivAt.fun_pow 2).fun_add (h.snd.hasDerivAt.fun_pow 2)
    simp [field_eq] at hh
    convert hh using 1
    · rfl
    dsimp [R, radiusSq]
    ring
  have hc : Continuous R := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have he : R 0 = R T := by simpa [R] using congrArg radiusSq (hp 0).symm
  obtain ⟨t, _, ht⟩ := exists_hasDerivAt_eq_zero hT hc.continuousOn he fun t _ => hd t
  have hz : R t ≠ 0 := by
    intro h
    change (γ t).1 ^ 2 + (γ t).2 ^ 2 = 0 at h
    have h₁ : (γ t).1 = 0 := by nlinarith [sq_nonneg (γ t).2]
    have h₂ : (γ t).2 = 0 := by nlinarith [sq_nonneg (γ t).1]
    exact hn (γ t) (mem_range_self t) (by simp [field_eq, h₁, h₂])
  refine ⟨γ t, mem_range_self t, ?_⟩
  change R t = 1
  exact (sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (mul_ne_zero two_ne_zero hz))).symm

theorem limitCycles_eq : limitCycles (field P Q) = {circle} := by
  ext s
  constructor
  · intro hs
    exact unique hs.1
  rintro rfl
  exact ⟨periodic, univ, isOpen_univ, subset_univ _, fun _ hs _ => unique hs⟩

end Dulac.CircleExample

#print axioms Dulac.CircleExample.limitCycles_eq
