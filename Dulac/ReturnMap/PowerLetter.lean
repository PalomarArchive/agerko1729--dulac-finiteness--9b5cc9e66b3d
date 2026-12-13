module

public import Dulac.ReturnMap.Alphabet
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! # Height-zero letters and their leading values -/

namespace Dulac.ReturnMap

open Dulac.Algebra Filter Set Function Asymptotics
open scoped Topology

noncomputable section

variable {f : Map}

theorem rpow_right {r : ℝ} (h : 0 < r) : Tendsto (fun s : ℝ => s^r) right right := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,eventually_mem_nhdsWithin.mono fun t ht => Real.rpow_pos_of_pos ht r⟩
  have h₀ : Tendsto id right (𝓝 (0 : ℝ)) := tendsto_id.mono_right nhdsWithin_le_nhds
  simpa [Real.zero_rpow h.ne'] using h₀.rpow_const (Or.inr h.le)

theorem pow_log_zero {r : ℝ} (h : 0 < r) : Tendsto (fun s : ℝ => s^r * Real.log s) right (𝓝 0) := by
  simpa only [mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero h

theorem single_right : Tendsto (fun t : ℝ => fun _ : Fin 1 => t) right (orthant 1) := by
  refine tendsto_orthant_iff.mpr ⟨eventually_mem_nhdsWithin.mono fun t ht _ => ht,?_⟩
  exact tendsto_pi_nhds.mpr fun _ => tendsto_id.mono_right nhdsWithin_le_nhds

theorem PowerLog.lead (P : PowerLog f) : Tendsto (fun t => f t / t^P.ρ) right (𝓝 P.c) := by
  have ht := P.coeff.tendsto
  rw [P.coeff.zero.constant_eq P.value] at ht
  have h₁ := single_right.comp (rpow_right P.dpos)
  have h₂ := Complex.continuous_ofReal.continuousAt.tendsto.comp (pow_log_zero P.kpos)
  have hc : Tendsto (fun t => ((f t / t^P.ρ : ℝ) : ℂ)) right (𝓝 (P.c : ℂ)) := by
    refine (ht.comp (h₁.prodMk h₂)).congr' ?_
    filter_upwards [P.eqn,eventually_mem_nhdsWithin] with t he hp
    rw [Complex.ofReal_div,he,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hp _).ne')]
    rfl
  exact Complex.continuous_re.continuousAt.tendsto.comp hc

def PowerLog.letter (P : PowerLog f) (i : IncreasingGerm f) : Letter :=
  .power i P.pos P.rpos P.lead

theorem PowerLog.admissible (P : PowerLog f) (i : IncreasingGerm f) : Admissible (P.letter i) :=
  .power _ rfl P

theorem Regular.unit (h : Regular f) :
    ∃ u : Map, AnalyticAt ℝ u 0 ∧ 0 < u 0 ∧ ∀ᶠ t in right, f t = t * u t := by
  obtain ⟨g,⟨p,hp⟩,hz,hd,he⟩ := h
  refine ⟨dslope g 0,⟨p.fslope,hp.has_fpower_series_dslope_fslope⟩,by simpa,?_⟩
  filter_upwards [he] with t ht
  rw [ht]
  simpa [hz] using (sub_smul_dslope g 0 t).symm

theorem Regular.lead (h : Regular f) : ∃ c > 0, Tendsto (fun t => f t / t^(1 : ℝ)) right (𝓝 c) := by
  obtain ⟨u,hu,hp,he⟩ := h.unit
  refine ⟨u 0,hp,(hu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [he,eventually_mem_nhdsWithin] with t he' ht
  rw [he',Real.rpow_one,mul_div_cancel_left₀ _ ht.ne']

theorem Regular.inc (h : Regular f) : IncreasingGerm f := by
  obtain ⟨g,ha,hz,hd,he⟩ := h
  have ht : ∀ᶠ x in 𝓝 0, AnalyticAt ℝ g x ∧ 0 < deriv g x :=
    ha.eventually_analyticAt.and (ha.deriv.continuousAt (Ioi_mem_nhds hd))
  obtain ⟨a,b,h₀,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp ht
  have hs : StrictMonoOn g (Ioo a b) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun _ hx => (hab hx).1.continuousAt.continuousWithinAt)
      (fun _ hx => (hab (interior_subset hx)).2)
  have hm : ∀ᶠ x in right, x ∈ Ioo a b := mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds h₀)
  have hp : ∀ᶠ x in right, 0 < f x := by
    filter_upwards [he,hm,eventually_mem_nhdsWithin] with x he' hx hx'
    simpa [hz,he'] using hs h₀ hx hx'
  have hc : Tendsto f right (𝓝 0) := by
    simpa [hz] using (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he.symm
  exact ⟨tendsto_nhdsWithin_iff.mpr ⟨hc,hp⟩,_,hm.and he,fun _ hx _ hy hxy =>
    by rw [hx.2,hy.2]; exact hs hx.1 hy.1 hxy⟩

def Regular.letter (h : Regular f) : Letter :=
  .power h.inc h.lead.choose_spec.1 zero_lt_one h.lead.choose_spec.2

theorem Regular.admissible (h : Regular f) : Admissible h.letter := .regular _ rfl h

end
end Dulac.ReturnMap
