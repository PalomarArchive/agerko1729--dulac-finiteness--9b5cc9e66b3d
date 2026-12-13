module

public import Dulac.Scales.Equation

@[expose] public section

/-! # Identification of the inverse correction on the physical graph -/

namespace Dulac.Scales

open Dulac.Algebra Dulac.ReturnMap Filter Function
open scoped Topology

noncomputable section

variable {G : Graph} {f v u m : Germ}

def scaledLog (A : Action) (m u : Germ) (t : ℝ) :=
  m t ^ A.k * (A.μ * Real.log (m t) - Real.log (u t))

theorem Source.scaledLog (hm : Source G m) (hu : Source G u) (A : Action) :
    Rep G (scaledLog A m u) := (hm.natPow _).mul ((hm.log.const_mul _).sub hu.log)

/-- The shifted source coefficient and the inverse target coefficient
are evaluated separately. The equation is solved on independent
domains before the normalized real inverse is substituted. -/
theorem inverse_unit (P : Paired f) (hu : Tendsto u right right) (hu' : Reg G u)
    (hm : Source G m) (hm' : Single G m) (hv : Tendsto v right right)
    (he : ∀ᶠ t in right, f (v t) = u t) (hr : Ratio v m 1)
    (hd : Reg G (scaledLog P.A m u)) : Reg G (v / m) := by
  obtain ⟨C,V,hC,hV,hlog⟩ := P.log_split
  obtain ⟨M,hM,hm₀,hmv⟩ := hm'.reg.limit_rep hm.zero
  obtain ⟨D,hD,hd₀,hdv⟩ := hd.limit_rep (base_rate P hv hm.tends he hr)
  obtain ⟨d,hd',c,hc,hcm⟩ := hm'
  obtain ⟨F,hF,hfv,_⟩ := hC.shift_power d hd' hc
  have huc : Tendsto (fun t => (u t : ℂ)) right (𝓝 0) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (hu.mono_right nhdsWithin_le_nhds)
  obtain ⟨Y,hY,hy⟩ := hu'.values.analytic huc hV
  let R := fun x z => rest P.A (M x) z (F x z + Y x)
  have hR : InParam R := rest_param _ hM (hF.add (InParam.lift hY))
  obtain ⟨U,hU,himp⟩ := equation_implicit P.A hM hD hR hm₀ hd₀
  let W := fun t => v t / m t - 1
  let Z := fun t => (W t : ℂ)
  have hW : Tendsto W right (𝓝 0) := by simpa [W] using hr.sub_const 1
  have hZ : Tendsto Z right (𝓝 0) := Complex.continuous_ofReal.continuousAt.tendsto.comp hW
  have hj := G.tendsto.prodMk hZ
  have hv' : ∀ᶠ t in right, 0 < v t := hv.eventually self_mem_nhdsWithin
  have hval : Reg G W := by
    refine ⟨U,hU,?_⟩
    filter_upwards [hm.pos,hv',he,hmv,hdv,hy,hj.eventually hfv,hj.eventually himp,
      hv.eventually hlog] with t hmpos hvpos he hm' hd' hy' hf' heq hs
    symm
    apply heq
    have hscale : c * monomial (G.y t) d * (1 + (Z t).re) = v t := by
      change c * G.pow d t * (1 + (v t / m t - 1)) = _
      rw [← congrFun hcm t]
      field_simp
      ring
    have hshift : F (G.y t) (Z t) = C (fun _ => v t) := by
      simpa only [hscale] using hf' (Complex.ofReal_im _)
    change Y (G.y t) = V (u t) at hy'
    rw [he] at hs
    change equation P.A M D R (G.y t) (Z t) = 0
    simp only [equation,R,hshift,hy',← hs,hm',hd']
    exact equation_real P.A hmpos hvpos
  refine (hval.add (Reg.const G 1)).congr (.of_forall fun t => ?_)
  exact sub_add_cancel _ _

/-- Inversion applies only at the rate recovered from a balanced
bracket. An unmatched inverse need not preserve the source form. -/
theorem inverse_source (P : Paired f) (ha : Anchored G) (hu : Source G u) (hm : Source G m)
    (hm' : Single G m) (hv : Tendsto v right right) (he : ∀ᶠ t in right, f (v t) = u t)
    (hr : Ratio v m 1) : Achieves G (fun H => Source H v) := by
  refine (hu.rep.bounded ha hu.zero).bind fun H hext hH hU => ?_
  have hlog := (hm.carry hext).scaledLog (hu.carry hext) P.A
  obtain ⟨J,hj,ha',hD⟩ := hlog.bounded hH (base_rate P hv hm.tends he hr)
  have hmJ := hm.carry (hext.trans hj)
  have h := inverse_unit P hu.tends (hj.reg hU) hmJ (hm'.carry (hext.trans hj) hm.zero) hv he hr hD
  refine ⟨J,hj,ha',hmJ.mul_unit h one_pos hr ?_⟩
  exact hm.pos.mono fun _ ht => (mul_div_cancel₀ _ ht.ne').symm

theorem realizes_inverse (P : Paired f) (hu : Realizes u) (hv : Tendsto v right right)
    (he : ∀ᶠ t in right, f (v t) = u t) (hr : PowerRate v) : Realizes v := by
  intro G s ha hs
  refine (hu G s ha hs).bind fun H hext hH hU => ?_
  refine ((hs.carry hext).base hH hr).bind fun J hj hJ ⟨m,hm,hm',hr'⟩ => ?_
  exact inverse_source P hJ (hU.carry hj) hm hm' (hv.comp hs.tends) (hs.tends.eventually he) hr'

end
end Dulac.Scales
