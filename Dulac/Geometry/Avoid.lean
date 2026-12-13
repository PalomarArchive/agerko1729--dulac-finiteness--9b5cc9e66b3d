module

public import Dulac.Geometry.Move
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.Infinite

@[expose] public section

/-!
# Removing finitely many obstructions in the unbounded components

Given a bounded set K and a finite set Z of points reachable from infinity
off K, we construct a continuous map of the ambient space to the complement
of Z fixing K. This will allow a zero-free extension of a vector field from
a periodic orbit unless a zero is trapped in a bounded component.
-/

namespace Dulac.Geometry

open Set Function Bornology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def clamp (r : ℝ) (u : E) := (r / max r ‖u‖) • u

theorem continuous_clamp {r : ℝ} (hr : 0 < r) : Continuous (clamp r : E → E) :=
  (continuous_const.div (continuous_const.max continuous_norm)
    (fun u => (hr.trans_le (le_max_left _ ‖u‖)).ne')).smul continuous_id

theorem clamp_small {r : ℝ} (hr : 0 < r) {u : E} (hu : ‖u‖ ≤ r) : clamp r u = u := by
  simp [clamp, max_eq_left hu, hr.ne']

theorem clamp_large {r : ℝ} (hr : 0 < r) {u : E} (hu : r ≤ ‖u‖) : ‖clamp r u‖ = r := by
  rw [clamp, max_eq_right hu, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr (hr.trans_le hu)),
    div_mul_cancel₀ _ (hr.trans_le hu).ne']

def ReachableFromInfinity (K : Set E) (x : E) : Prop :=
  ∃ U : Set E, IsOpen U ∧ IsPreconnected U ∧ U ⊆ Kᶜ ∧ ¬ IsBounded U ∧ x ∈ U

/-- All preimages of the obstructing points are still reachable from infinity.
The moved point has no preimage after clamping. -/
theorem avoid_finite {K Z : Set E} (hK : IsBounded K) (hZ : Z.Finite)
    (h : ∀ z ∈ Z, ReachableFromInfinity K z) :
    ∃ f : E → E, Continuous f ∧ EqOn f id K ∧ ∀ x, f x ∉ Z := by
  classical
  obtain ⟨R, hR, hKR⟩ := hK.exists_pos_norm_lt
  generalize heq : Z.ncard = n
  induction n using Nat.strong_induction_on generalizing Z with
  | h n ih =>
    rcases Z.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨id, continuous_id, fun _ _ => rfl, by simp⟩
    obtain ⟨U, ho, hc, hd, hu, hxU⟩ := h x hx
    have hy : ∃ y ∈ U, R < ‖y‖ := by
      by_contra! hle
      exact hu (isBounded_iff_forall_norm_le.mpr ⟨R, hle⟩)
    obtain ⟨y, hyU, hyR⟩ := hy
    obtain ⟨g, hg, hgi, hgfix, hgy⟩ := canMove_of_preconnected ho hc hyU hxU
    let A := g ⁻¹' Z
    have hA : A.Finite := hZ.preimage hgi.injOn
    obtain ⟨r, ⟨hr, hry⟩, hnorm⟩ := (Ioo_infinite hyR).exists_notMem_finite (hA.image norm)
    have hr0 := hR.trans hr
    let B := {u ∈ A | ‖u‖ < r}
    have hBA : B ⊆ A := fun _ hv => hv.1
    have hyA : y ∈ A := by change g y ∈ Z; rwa [hgy]
    have hyB : y ∉ B := fun ht => (not_lt.mpr hry.le) ht.2
    have hlt : B.ncard < n := calc
      _ < A.ncard := ncard_lt_ncard (ssubset_of_subset_of_ne hBA
        (fun he => hyB (he.symm ▸ hyA))) hA
      _ ≤ Z.ncard := ncard_le_ncard_of_injOn g (fun _ hz => hz) hgi.injOn hZ
      _ = n := heq
    have hreach : ∀ z ∈ B, ReachableFromInfinity K z := by
      intro z hz
      by_cases hzu : z ∈ U
      · exact ⟨U, ho, hc, hd, hu, hzu⟩
      · have hgz : g z = z := hgfix hzu
        have hzZ : g z ∈ Z := hz.1
        exact h z (hgz ▸ hzZ)
    obtain ⟨f, hf, hfix, hfB⟩ := ih _ hlt (hA.subset hBA) hreach rfl
    refine ⟨g ∘ clamp r ∘ f, hg.comp ((continuous_clamp hr0).comp hf), ?_, ?_⟩
    · intro u huK
      simp only [comp_apply, hfix huK, id_eq, clamp_small hr0 ((hKR u huK).trans hr).le]
      exact hgfix (fun hU => hd hU huK)
    · intro u huZ
      have ha : clamp r (f u) ∈ A := huZ
      rcases lt_or_ge ‖f u‖ r with hsmall | hlarge
      · rw [clamp_small hr0 hsmall.le] at ha
        exact hfB u ⟨ha, hsmall⟩
      · exact hnorm ⟨_, ha, clamp_large hr0 hlarge⟩

end Dulac.Geometry
