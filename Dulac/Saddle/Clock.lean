module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section

/-! # Removing a positive time factor on a compact orbit segment -/

noncomputable section

open Set Filter Topology Function

namespace Dulac.Saddle

/-- The inverse of the time integral preserves both endpoints in order. -/
theorem clock {a : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hc : ContinuousOn a (Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, 0 < a t) :
    ∃ S > 0, ∃ k : ℝ ≃o ℝ, k 0 = 0 ∧ k S = T ∧
      ∀ t ∈ Icc 0 S, HasDerivAt k (a (k t))⁻¹ t := by
  let u (t : ℝ) := a (projIcc 0 T hT.le t).val
  have hu : Continuous u := hc.domRestrict.comp continuous_projIcc
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT.le) hc
  let m := a x
  have hmp : 0 < m := hp x hx
  have hl (t : ℝ) : m ≤ u t := hm (projIcc 0 T hT.le t).property
  let F (t : ℝ) := ∫ s in 0..t, u s
  have h₀ : F 0 = 0 := by simp [F]
  have hd (t : ℝ) : HasDerivAt F (u t) t := (hu.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hf : Continuous F := continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt
  have hs : StrictMono F := strictMono_of_hasDerivAt_pos hd fun t ↦ hmp.trans_le (hl t)
  have hg : Monotone (fun t ↦ F t - t * m) := by
    apply monotone_of_hasDerivAt_nonneg (f' := fun t ↦ u t - 1*m)
    · exact fun t ↦ (hd t).sub ((hasDerivAt_id t).mul_const m)
    · intro t; rw [one_mul]; exact sub_nonneg.mpr (hl t)
  have hsurj : Surjective F := by
    intro y
    rcases le_total 0 y with h | h
    · have hi := hg (div_nonneg h hmp.le)
      change F 0 - 0*m ≤ F (y/m) - y/m*m at hi
      rw [h₀,zero_mul,sub_zero,div_mul_cancel₀ _ hmp.ne'] at hi
      exact intermediate_value_univ 0 (y/m) hf ⟨h₀.trans_le h,sub_nonneg.mp hi⟩
    · have hi := hg (div_nonpos_of_nonpos_of_nonneg h hmp.le)
      change F (y/m) - y/m*m ≤ F 0 - 0*m at hi
      rw [h₀,zero_mul,sub_zero,div_mul_cancel₀ _ hmp.ne'] at hi
      exact intermediate_value_univ (y/m) 0 hf ⟨sub_nonpos.mp hi,h.trans_eq h₀.symm⟩
  let e := hs.orderIsoOfSurjective F hsurj
  have he (t : ℝ) : F (e.symm t) = t := e.apply_symm_apply t
  have hk₀ : e.symm 0 = 0 := hs.injective ((he 0).trans h₀.symm)
  have hkT : e.symm (F T) = T := e.symm_apply_apply T
  refine ⟨F T,h₀.symm.trans_lt (hs hT),e.symm,hk₀,hkT,?_⟩
  intro t ht
  have hk : e.symm t ∈ Icc 0 T := ⟨hk₀.symm.trans_le (e.symm.monotone ht.1),
    (e.symm.monotone ht.2).trans_eq hkT⟩
  have heq : u (e.symm t) = a (e.symm t) := by simp [u,projIcc_of_mem _ hk]
  rw [←heq]
  exact HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (hd (e.symm t))
    (hmp.trans_le (hl _)).ne' (Eventually.of_forall he)

end Dulac.Saddle
