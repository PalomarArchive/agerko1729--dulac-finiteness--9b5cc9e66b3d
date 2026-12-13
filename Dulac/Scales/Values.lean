module

public import Dulac.Scales.Source
public import Dulac.Algebra.UnitEvaluation

@[expose] public section

/-! # Complex factors evaluated on the physical graph -/

namespace Dulac.Scales

open Dulac.Algebra Dulac.ReturnMap Filter Function
open scoped Topology

noncomputable section

def Values (G : Graph) (f : ℝ → ℂ) : Prop :=
  ∃ U : Point G.n → ℂ, InChamber U ∧ U ∘ G.y =ᶠ[right] f

variable {G H : Graph} {f g : ℝ → ℂ} {u : Germ}

theorem Reg.values (h : Reg G u) : Values G (fun t => u t) := h

theorem Values.real (h : Values G f) (he : ∀ᶠ t in right, f t = (u t : ℂ)) : Reg G u := by
  obtain ⟨U,hu,hf⟩ := h
  exact ⟨U,hu,hf.trans he⟩

theorem Values.mul (h : Values G f) (k : Values G g) : Values G (f*g) := by
  obtain ⟨U,hu,hf⟩ := h
  obtain ⟨V,hv,hg⟩ := k
  exact ⟨_,hu.mul hv,hf.mul hg⟩

theorem Values.analytic {F : ℂ → ℂ} {c : ℂ} (h : Values G f) (ht : Tendsto f right (𝓝 c))
    (ha : AnalyticAt ℂ F c) : Values G (F ∘ f) := by
  obtain ⟨U,hu,hf⟩ := h
  have he := tendsto_nhds_unique ((hu.tendsto_constant.comp G.tendsto).congr' hf) ht
  refine ⟨_,hu.analytic_comp (he.symm ▸ ha),hf.mono fun _ h => congrArg F h⟩

theorem Extends.values (he : Extends G H) (h : Values G f) : Values H f := by
  obtain ⟨M,hm⟩ := he
  obtain ⟨U,hu,hf⟩ := h
  refine ⟨_,hu.monomial M hm.row (c := 1) (fun _ => zero_lt_one),?_⟩
  filter_upwards [hf] with t ht
  simp only [comp_apply,hm.map]
  exact ht

/-- Complexification of a real analytic germ by scalar extension of
its Taylor coefficients. -/
theorem extend_real {F : Germ} (h : AnalyticAt ℝ F 0) :
    ∃ V : ℂ → ℂ, AnalyticAt ℂ V 0 ∧ ∀ᶠ t : ℝ in 𝓝 0, V t = F t := by
  obtain ⟨p,hp⟩ := h
  let q := FormalMultilinearSeries.ofScalars ℂ (fun i => (p.coeff i : ℂ))
  have he : q.radius = p.radius := by
    have hh (n : ℕ) : ‖q n‖ = ‖p n‖ := by
      rw [show ‖q n‖ = ‖(p.coeff n : ℂ)‖ from FormalMultilinearSeries.ofScalars_norm _ _ _,
        Complex.norm_real,FormalMultilinearSeries.norm_apply_eq_norm_coef]
    simp only [FormalMultilinearSeries.radius,hh]
  have hq := (q.hasFPowerSeriesOnBall (he.symm ▸ hp.radius_pos)).hasFPowerSeriesAt
  refine ⟨q.sum,hq.analyticAt,?_⟩
  have ht : Tendsto Complex.ofReal (𝓝 0) (𝓝 0) := Complex.continuous_ofReal.tendsto 0
  filter_upwards [hasFPowerSeriesAt_iff.mp hp,ht.eventually hq.eventually_hasSum] with t hp hq
  have hu := Complex.ofRealCLM.hasSum hp
  simp only [zero_add,q,FormalMultilinearSeries.ofScalars_apply_eq] at hq
  apply hq.unique
  simpa [smul_eq_mul,mul_comm] using hu

theorem Reg.analytic {F : Germ} (h : Reg G u) (ht : Tendsto u right (𝓝 0))
    (ha : AnalyticAt ℝ F 0) : Reg G (F ∘ u) := by
  obtain ⟨V,hV,he⟩ := extend_real ha
  exact (h.values.analytic (Complex.continuous_ofReal.continuousAt.tendsto.comp ht) hV).real (ht.eventually he)

/-- The analytic unit is normalized off the graph. Its imaginary part
is only required to vanish along the graph. -/
structure Normalized (G : Graph) (u : Germ) where
  a : Exponent G.n
  nonzero : a ≠ 0
  c : ℝ
  pos : 0 < c
  unit : Point G.n → ℂ
  hu : InChamber unit
  limit : Tendsto unit (orthant G.n) (𝓝 1)
  eqn : ∀ᶠ t in right, (unit (G.y t)).im = 0 ∧ u t = c * G.pow a t * (unit (G.y t)).re

theorem Factored.normalized (h : Factored G u) : Nonempty (Normalized G u) := by
  obtain ⟨a,ha,V,⟨U,hU,hv⟩,⟨c,hc,hl⟩,he⟩ := h
  let R := fun x => ((c⁻¹ : ℝ) : ℂ) * U x
  have hlim : Tendsto R (orthant G.n) (𝓝 1) := by
    have ht := hU.tendsto_constant.const_mul ((c⁻¹ : ℝ) : ℂ)
    rw [constant hU hv hl, ← Complex.ofReal_mul,inv_mul_cancel₀ hc.ne',Complex.ofReal_one] at ht
    exact ht
  refine ⟨⟨a,ha,c,hc,R,hU.scale _,hlim,?_⟩⟩
  filter_upwards [hv,he] with t ht he
  simp only [R,ht,← Complex.ofReal_mul,Complex.ofReal_re,Complex.ofReal_im,true_and,he,Pi.mul_apply]
  field_simp

theorem Normalized.eval (h : Normalized G u) {C : Point 1 → ℂ} (hc : InChamber C) :
    Values G (fun t => C (fun _ => u t)) := by
  obtain ⟨U,hU,he⟩ := hc.eval_unit h.a h.nonzero h.pos h.hu h.limit
  refine ⟨U,hU,?_⟩
  filter_upwards [G.tendsto.eventually he,h.eqn] with t ht he
  simpa only [comp_apply,he.2,Graph.pow] using ht he.1

end
end Dulac.Scales
