module

public import Dulac.Trajectory
public import Dulac.TimeChange.Clock

@[expose] public section

/-!
# Orbit images and time changes

To change the speed of traversal of a periodic trajectory it suffices that the
factor be continuous and nonzero *on the trajectory*. For the transfer of
isolation we impose the same conditions on an open neighbourhood.
-/

namespace Dulac

open Function Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X Y : E → E} {s U : Set E} {f : E → ℝ}

/-- Removing a continuous nonvanishing scalar factor preserves periodic orbit images. -/
theorem IsPeriodicOrbit.of_smul (hs : IsPeriodicOrbit X s)
    (hf : ContinuousOn f s) (hn : ∀ x ∈ s, f x ≠ 0)
    (hXY : ∀ x ∈ s, X x = f x • Y x) : IsPeriodicOrbit Y s := by
  obtain ⟨γ, hγ, ⟨T, hT, hp⟩, ⟨a, b, hab⟩, hs⟩ := hs
  have hm (t : ℝ) : γ t ∈ s := hs ▸ mem_range_self t
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  obtain ⟨g, hg, hd, S, hS, hgS⟩ := periodic_clock (hf.comp_continuous hc hm) hT
    (fun t => congrArg f (hp t)) (fun t => hn _ (hm t))
  refine ⟨γ ∘ g, ?_, ?_, ?_, (hg.range_comp γ).trans hs⟩
  · intro t
    have h := (hγ (g t)).scomp t (hd t)
    rw [hXY _ (hm (g t))] at h
    simpa only [comp_apply, inv_smul_smul₀ (hn _ (hm (g t)))] using h
  · have hper : Periodic (γ ∘ g) S := by
      intro t
      rw [comp_apply, comp_apply, hgS, hp]
    rcases lt_or_gt_of_ne hS with hn | hp
    · exact ⟨-S, neg_pos.mpr hn, hper.neg⟩
    · exact ⟨S, hp, hper⟩
  · obtain ⟨u, hu⟩ := hg a
    obtain ⟨v, hv⟩ := hg b
    exact ⟨u, v, by simpa only [comp_apply, hu, hv] using hab⟩

/-- Multiplying by the factor preserves the same orbit images. -/
theorem IsPeriodicOrbit.smul (hs : IsPeriodicOrbit X s)
    (hf : ContinuousOn f s) (hn : ∀ x ∈ s, f x ≠ 0)
    (hYX : ∀ x ∈ s, Y x = f x • X x) : IsPeriodicOrbit Y s := by
  apply hs.of_smul (hf.inv₀ hn) (fun x hx => inv_ne_zero (hn x hx))
  intro x hx
  simp only [Pi.inv_apply, hYX x hx, inv_smul_smul₀ (hn x hx)]

/-- On an open set where the two fields differ by a continuous, nonvanishing
factor, every isolated periodic orbit of the first is isolated for the second. -/
theorem IsLimitCycle.of_smul_on (hs : IsLimitCycle X s)
    (ho : IsOpen U) (hsU : s ⊆ U) (hf : ContinuousOn f U) (hn : ∀ x ∈ U, f x ≠ 0)
    (hXY : ∀ x ∈ U, X x = f x • Y x) : IsLimitCycle Y s := by
  obtain ⟨hs, V, hV, hsV, huniq⟩ := hs
  refine ⟨hs.of_smul (hf.mono hsU) (fun x hx => hn x (hsU hx))
    (fun x hx => hXY x (hsU hx)), V ∩ U, hV.inter ho, subset_inter hsV hsU, ?_⟩
  intro s' hs' hs'VU
  have hs'U : s' ⊆ U := hs'VU.trans inter_subset_right
  exact huniq _ (hs'.smul (hf.mono hs'U) (fun x hx => hn x (hs'U hx))
    (fun x hx => hXY x (hs'U hx))) (hs'VU.trans inter_subset_left)

end Dulac
