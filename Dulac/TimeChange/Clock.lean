module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

/-!
# Changing the time variable on a closed trajectory

A continuous nowhere-zero periodic function has a global primitive with a differentiable
inverse. The increment of the primitive over one period is constant and nonzero.
The negative case corresponds to reversing the direction of time.
-/

namespace Dulac

open Function

private theorem positive_clock {f : ℝ → ℝ} {T : ℝ} (hf : Continuous f)
    (hT : 0 < T) (hper : Periodic f T) (hpos : ∀ t, 0 < f t) :
    ∃ g : ℝ → ℝ, Surjective g ∧ (∀ t, HasDerivAt g (f (g t))⁻¹ t) ∧
      ∃ S : ℝ, 0 < S ∧ ∀ t, g (t + S) = g t + T := by
  let F := fun t : ℝ => ∫ u in 0..t, f u
  have hD (t : ℝ) : HasDerivAt F (f t) t := (hf.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hmono : StrictMono F := strictMono_of_hasDerivAt_pos hD hpos
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun t => (hD t).continuousAt
  have hS : 0 < F T := by
    simpa only [F, intervalIntegral.integral_same] using hmono hT
  have hsurj : Surjective F := hc.surjective
    (hper.tendsto_atTop_intervalIntegral_of_pos hS hT)
    (hper.tendsto_atBot_intervalIntegral_of_pos hS hT)
  let e : ℝ ≃o ℝ := hmono.orderIsoOfSurjective F hsurj
  have he (t : ℝ) : F (e.symm t) = t := e.apply_symm_apply t
  refine ⟨e.symm, e.symm.surjective, ?_, F T, hS, ?_⟩
  · intro t
    exact HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (hD (e.symm t))
      (hpos (e.symm t)).ne' (Filter.Eventually.of_forall he)
  · intro t
    apply hmono.injective
    rw [he]
    have h : F (e.symm t + T) = F (e.symm t) + F T := by
      simpa only [F, zero_add] using
        hper.intervalIntegral_add_eq_add 0 (e.symm t) hf.intervalIntegrable
    rw [h, he]

/-- Inverse change of time, allowing the increment `S` to be negative. -/
theorem periodic_clock {f : ℝ → ℝ} {T : ℝ} (hf : Continuous f)
    (hT : 0 < T) (hper : Periodic f T) (hnz : ∀ t, f t ≠ 0) :
    ∃ g : ℝ → ℝ, Surjective g ∧ (∀ t, HasDerivAt g (f (g t))⁻¹ t) ∧
      ∃ S : ℝ, S ≠ 0 ∧ ∀ t, g (t + S) = g t + T := by
  by_cases hp : ∀ t, 0 < f t
  · obtain ⟨g, hg, hd, S, hS, hgS⟩ := positive_clock hf hT hper hp
    exact ⟨g, hg, hd, S, hS.ne', hgS⟩
  · push Not at hp
    obtain ⟨t₀, ht₀⟩ := hp
    have hn (t : ℝ) : f t < 0 := by
      by_contra! ht
      obtain ⟨u, hu⟩ := intermediate_value_univ t₀ t hf ⟨ht₀, ht⟩
      exact hnz u hu
    have hper' : Periodic (fun t => -f t) T := fun t => congrArg Neg.neg (hper t)
    obtain ⟨g, hg, hd, S, hS, hgS⟩ :=
      positive_clock hf.neg hT hper' (fun t => neg_pos.mpr (hn t))
    refine ⟨fun t => g (-t), ?_, ?_, -S, neg_ne_zero.mpr hS.ne', ?_⟩
    · intro t
      obtain ⟨u, hu⟩ := hg t
      exact ⟨-u, by simpa only [neg_neg] using hu⟩
    · intro t
      simpa only [comp_def, Pi.neg_apply, id_eq, inv_neg, mul_neg, mul_one, neg_neg] using
        (hd (-t)).comp t (hasDerivAt_id t).neg
    · intro t
      simpa only [neg_add, neg_neg] using hgS (-t)

end Dulac
