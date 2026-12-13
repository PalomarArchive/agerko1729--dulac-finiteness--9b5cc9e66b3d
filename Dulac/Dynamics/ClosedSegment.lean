module

/-
Copyright (C) 2026 by Alex Gerko. See docs/FourCycles-LICENSE.txt.
The periodic extension is adapted from FourCycles/FirstHit.lean.
-/
public import Dulac.Dynamics.Invariant
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Algebra.Order.ToIntervalMod

@[expose] public section

/-!
# Finite segments of autonomous trajectories
-/

namespace Dulac

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : E → E} {f : ℝ → E}

/-- Extend a closed solution segment by its period. At the seam the two
derivatives match because the equation is autonomous. -/
theorem extend_closed {T : ℝ} (hT : 0 < T) (he : f T = f 0)
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (X (f t)) t) :
    ∃ g : ℝ → E, (∀ t, HasDerivAt g (X (g t)) t) ∧ Function.Periodic g T ∧
      EqOn g f (Icc 0 T) ∧ range g = f '' Ico 0 T := by
  let g (t : ℝ) := f (toIcoMod hT 0 t)
  have hp : Function.Periodic g T := fun t => congrArg f (toIcoMod_add_right hT 0 t)
  have hc : EqOn g f (Ico 0 T) := by
    intro t ht
    exact congrArg f ((toIcoMod_eq_self hT).mpr (by simpa using ht))
  have h₀ := hc (left_mem_Ico.mpr hT)
  have hcc : EqOn g f (Icc 0 T) := by
    intro t ht
    rcases ht.2.lt_or_eq with hh | rfl
    · exact hc ⟨ht.1, hh⟩
    · simpa [he, h₀] using hp 0
  have hright (t) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt g (X (g t)) (Icc 0 T) t := by
    rw [hcc ht]
    exact (hf t ht).hasDerivWithinAt.congr_of_mem (fun _ hu => hcc hu) ht
  have hleft : HasDerivWithinAt g (X (g 0)) (Icc (-T) 0) 0 := by
    have hg : HasDerivAt (fun t => f (t + T)) (X (g 0)) 0 := by
      apply HasDerivAt.comp_add_const
      rw [zero_add, h₀, ← he]
      exact hf T (right_mem_Icc.mpr hT.le)
    refine hg.hasDerivWithinAt.congr_of_mem ?_ ⟨neg_nonpos.mpr hT.le, le_rfl⟩
    intro t ht
    exact (hp t).symm.trans (hcc ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hd (t) (ht : t ∈ Ico 0 T) : HasDerivAt g (X (g t)) t := by
    rcases ht.1.eq_or_lt with rfl | hpos
    · have hu := hleft.union (hright 0 (left_mem_Icc.mpr hT.le))
      rw [Icc_union_Icc_eq_Icc (neg_nonpos.mpr hT.le) hT.le] at hu
      exact hu.hasDerivAt (Icc_mem_nhds (neg_neg_of_pos hT) hT)
    · exact (hright t (Ico_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds hpos ht.2)
  refine ⟨g, ?_, hp, hcc, ?_⟩
  · intro t
    let m : ℤ := toIcoDiv hT 0 t
    have hm (s : ℝ) : g (s - m • T) = g s := congrArg f (toIcoMod_sub_zsmul hT 0 s m)
    have ha := hd _ (toIcoMod_mem_Ico' hT t)
    change HasDerivAt g (X (g (t - m • T))) (t - m • T) at ha
    rw [hm] at ha
    simpa only [hm] using ha.comp_sub_const t (m • T)
  · apply Subset.antisymm
    · rintro _ ⟨t, rfl⟩; exact ⟨_, toIcoMod_mem_Ico' hT t, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩; exact ⟨t, hc ht⟩

/-- Any closed positive-time segment starting at a regular point traces
a periodic orbit, even when the segment runs through several periods. -/
theorem periodicOrbit_of_closed {T : ℝ} (hT : 0 < T) (he : f T = f 0)
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (X (f t)) t) (hn : X (f 0) ≠ 0) :
    IsPeriodicOrbit X (f '' Ico 0 T) := by
  obtain ⟨g, hg, hp, hc, hr⟩ := extend_closed hT he hf
  refine ⟨g, hg, ⟨T, hT, hp⟩, ?_, hr⟩
  by_contra! h
  have hconst : g = fun _ => g 0 := funext fun t => h t 0
  have hd := hg 0
  rw [hc (left_mem_Icc.mpr hT.le), hconst] at hd
  exact hn (hd.unique (hasDerivAt_const 0 _))

/-- A segment starting in an invariant set remains there throughout
its interval of definition. -/
theorem OrbitInvariant.mem_Icc {s : Set E} (hs : OrbitInvariant X s) (hX : LocallyLipschitz X)
    {T : ℝ} (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (X (f t)) t) (h₀ : f 0 ∈ s) :
    ∀ t ∈ Icc 0 T, f t ∈ s := by
  obtain ⟨g, he, hg, hm⟩ := hs _ h₀
  have cf : ContinuousOn f (Icc 0 T) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have cg : ContinuousOn g (Icc 0 T) := fun t _ => (hg t).continuousAt.continuousWithinAt
  obtain ⟨k, hk⟩ := hX.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((isCompact_Icc.image_of_continuousOn cf).union (isCompact_Icc.image_of_continuousOn cg))
  have eq : EqOn f g (Icc 0 T) := ODE_solution_unique_of_mem_Icc_right (v := fun _ => X)
    (s := fun _ => f '' Icc 0 T ∪ g '' Icc 0 T) (fun _ _ => hk) cf
    (fun t ht => (hf t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩) cg
    (fun t _ => (hg t).hasDerivWithinAt)
    (fun t ht => Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) he.symm
  intro t ht
  rw [eq ht]
  exact hm t

end Dulac
