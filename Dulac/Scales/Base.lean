module

public import Dulac.Scales.Neutral
public import Dulac.ReturnMap.BracketRate

@[expose] public section

/-! # Choosing a monomial base at the rate of a bracket -/

namespace Dulac.Scales

open Dulac.Algebra Dulac.ReturnMap Filter Function
open scoped Topology

noncomputable section

variable {G H : Graph} {s u v f m : Germ}

/-- An exact single monomial on the current graph. -/
def Single (G : Graph) (m : Germ) : Prop :=
  ∃ a : Exponent G.n, a ≠ 0 ∧ ∃ c > (0 : ℝ), m = fun t => c * G.pow a t

theorem Single.reg (h : Single G m) : Reg G m := by
  obtain ⟨a,_,c,_,rfl⟩ := h
  exact (Reg.const _ _).mul (Reg.power _ _)

theorem Single.carry (h : Single G m) (he : Extends G H) (ht : Tendsto m right (𝓝 0)) : Single H m := by
  obtain ⟨a,_,c,hc,hm⟩ := h
  obtain ⟨M,hM⟩ := he
  rw [hM.pow] at hm
  refine ⟨_,?_,c,hc,hm⟩
  intro hz
  simp only [hz,Graph.pow_zero,mul_one] at hm
  exact hc.ne' (tendsto_nhds_unique (hm.symm ▸ tendsto_const_nhds) ht)

theorem Reg.inv {c : ℝ} (h : Reg G u) (ht : Tendsto u right (𝓝 c)) (hc : c ≠ 0) :
    Reg G u⁻¹ := by
  obtain ⟨U,hU,hv⟩ := h
  have he := constant hU hv ht
  refine ⟨_,hU.inv (by rw [he]; exact Complex.ofReal_ne_zero.mpr hc),?_⟩
  filter_upwards [hv] with t h
  simp [h]

theorem Source.base (hs : Source G s) (ha : Anchored G) (hr : PowerRate v) :
    Achieves G (fun H => ∃ m, Source H m ∧ Single H m ∧ Ratio (v ∘ s) m 1) := by
  obtain ⟨r,hr,c,hc,hlim⟩ := hr
  let u := fun t => s t^r
  have hu := hs.power hr
  obtain ⟨H,he,hH,a,ha',V,hv,⟨d,hd,ht⟩,heq⟩ := hu.rep.factor ha hu.tends
  let m := fun t => (c*d) * H.pow a t
  let U := fun t => (c*d) * (V t)⁻¹
  have hU : Reg H U := (Reg.const H (c*d)).mul (hv.inv ht hd.ne')
  have hl : Tendsto U right (𝓝 c) := by
    simpa [U,hd.ne'] using (ht.inv₀ hd.ne').const_mul (c*d)
  have he' : m =ᶠ[right] u*U := by
    filter_upwards [heq,ht.eventually_ne hd.ne'] with t h hne
    change s t^r = H.pow a t * V t at h
    simp only [m,Pi.mul_apply,u,U,h]
    field_simp
  have hm : Source H m := (hu.carry he).mul_unit hU hc hl he'
  refine ⟨H,he,hH,m,hm,⟨a,ha',c*d,mul_pos hc hd,rfl⟩,?_⟩
  have hq := (hlim.comp hs.tends).div hl hc.ne'
  rw [div_self hc.ne'] at hq
  refine hq.congr' ?_
  filter_upwards [he'] with t ht
  simp only [comp_apply,ht,Pi.mul_apply,Pi.div_apply,u,div_div]

theorem Source.natPow (hs : Source G s) (k : ℕ) : Rep G (fun t => s t^k) := by
  simpa only [Real.rpow_natCast] using hs.powers (k : ℝ)

theorem Reg.pow (hs : Reg G s) (k : ℕ) : Reg G (fun t => s t^k) := by
  induction k with
  | zero => simpa using Reg.const G 1
  | succ k ih =>
    exact (ih.mul hs).congr (.of_forall fun t => (pow_succ _ _).symm)

/-- The divergent target logarithm occurs only multiplied by the
appropriate power of the base. It then has a finite nonzero limit. -/
theorem base_rate (P : Paired f) (hv : Tendsto v right right) (hm : Tendsto m right right)
    (he : ∀ᶠ t in right, f (v t) = u t) (hr : Ratio v m 1) :
    Tendsto (fun t => m t^P.A.k * (P.A.μ * Real.log (m t) - Real.log (u t))) right (𝓝 P.A.a) := by
  have hv' := (P.lead.comp hv).mul ((hr.inv one_ne_zero).pow P.A.k)
  have hlog := (pow_log_zero (show (0 : ℝ) < P.A.k by exact_mod_cast P.A.rank)).comp hm
  have hi := (hlog.const_mul P.A.μ).add hv'
  simp only [mul_zero,inv_one,one_pow,mul_one,zero_add] at hi
  refine hi.congr' ?_
  filter_upwards [he,hv.eventually eventually_mem_nhdsWithin] with t ht hp
  simp only [comp_apply,Real.rpow_natCast,ht,level_one,div_pow]
  field_simp [(show 0 < v t from hp).ne']
  ring

end
end Dulac.Scales
