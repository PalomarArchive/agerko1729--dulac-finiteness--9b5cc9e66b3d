module

public import Dulac.Scales.Forward
public import Dulac.Algebra.ParamUnit

@[expose] public section

/-! # The power-log unit at a retained source (Lemma 6.20) -/

namespace Dulac.Scales

open Dulac.Algebra Dulac.ReturnMap Filter Function
open scoped Topology

noncomputable section

variable {G : Graph} {s f : Germ}

theorem Reg.limit_rep {c : ℝ} (hr : Reg G f) (ht : Tendsto f right (𝓝 c)) :
    ∃ U : Point G.n → ℂ, InChamber U ∧ Tendsto U (orthant G.n) (𝓝 (c : ℂ)) ∧
      ∀ᶠ t in right, U (G.y t) = (f t : ℂ) := by
  obtain ⟨U,hU,h⟩ := hr
  exact ⟨U,hU,constant hU h ht ▸ hU.tendsto_constant,h⟩

theorem realizes_power (P : PowerLog f) : Realizes f := by
  intro G s ha hs
  let u := fun t => f (s t) / s t ^ P.ρ
  let ℓ := fun t => s t^P.k * Real.log (s t)
  refine (hs.pow_log P.kpos ha).bind fun H he hb hl => ?_
  have hd := (hs.carry he).power P.dpos
  obtain ⟨J,hj,hJ,hf⟩ := hd.rep.factor hb hd.tends
  obtain ⟨N⟩ := hf.normalized
  have hr : Reg J ℓ := hj.reg hl
  obtain ⟨V,hV,h₀,hv⟩ := hr.limit_rep ((pow_log_zero P.kpos).comp hs.tends)
  obtain ⟨U,hU,hval⟩ := P.coeff.eval_unit N.a N.nonzero N.pos N.hu N.limit hV h₀
  have hu : Reg J u := by
    refine ⟨U,hU,?_⟩
    filter_upwards [J.tendsto.eventually hval,N.eqn,hv,hs.tends.eventually P.eqn,hs.pos]
      with t he' hn hv' hp hpos
    have hn' : N.c * monomial (J.y t) N.a * (N.unit (J.y t)).re = s t ^ P.δ := hn.2.symm
    rw [he' hn.1,hn',hv']
    simp only [u,Complex.ofReal_div,hp,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr
      (Real.rpow_pos_of_pos hpos P.ρ).ne')]
    rfl
  refine ⟨J,hj,hJ,((hs.carry (he.trans hj)).power P.rpos).mul_unit hu P.pos
    (P.lead.comp hs.tends) ?_⟩
  exact hs.pos.mono fun _ ht => (mul_div_cancel₀ _ (Real.rpow_pos_of_pos ht _).ne').symm

end
end Dulac.Scales
