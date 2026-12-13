module

public import Dulac.Scales.Values
public import Dulac.ReturnMap.PairLetter

@[expose] public section

/-! # Regular and contracting passages at a represented source -/

namespace Dulac.Scales

open Dulac.Algebra Dulac.ReturnMap Filter Function
open scoped Topology

noncomputable section

variable {G : Graph} {s f : Germ}

theorem realizes_regular (hf : Regular f) : Realizes f := by
  obtain ⟨u,hu,hp,he⟩ := hf.unit
  intro G s ha hs
  obtain ⟨H,hext,hH,hr⟩ := hs.rep.bounded ha hs.zero
  refine ⟨H,hext,hH,(hs.carry hext).mul_unit (hr.analytic hs.zero hu) hp
    (hu.continuousAt.tendsto.comp hs.zero) (hs.tends.eventually he)⟩

theorem Rep.sum {ι : Type*} {f : ι → Germ} {T : Finset ι} (h : ∀ i ∈ T, Rep G (f i)) :
    Rep G (fun t => ∑ i ∈ T, f i t) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using (Reg.const G 0).rep
  | insert i T hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem Source.low (h : Source G s) (c : ℝ) (k : ℕ) : Rep G (fun t => c / s t ^ k) := by
  refine ((h.powers (-(k : ℝ))).const_mul c).congr ?_
  filter_upwards [h.pos] with t ht
  simp [Real.rpow_neg ht.le,div_eq_mul_inv]

theorem Source.action (h : Source G s) (A : Action) : Rep G (A.run ∘ s) :=
  ((h.low _ _).add (Rep.sum (T := Finset.univ) (fun i _ => h.low (A.low i) i.val))).sub
    (h.log.const_mul A.μ)

theorem Source.tag (h : Source G s) (A : Action) (hG : Anchored G) :
    Achieves G (fun H => Source H (A.tag ∘ s)) := by
  have ht : Tendsto (A.tag ∘ s) right right := tendsto_nhdsWithin_iff.mpr
    ⟨A.tag_tends.comp h.tends,.of_forall (fun _ => Real.exp_pos _)⟩
  have hr : Rep G (Real.log ∘ (A.tag ∘ s)) := (h.action A).neg.congr
    (.of_forall fun t => by simp [Action.tag])
  exact hr.source hG ht

/-- Only the product of lateral factors is required to be real. -/
theorem realizes_paired (P : Paired f) : Realizes f := by
  intro G s ha hs
  refine (hs.tag P.A ha).bind fun H he hH htag => ?_
  refine (htag.rep.bounded hH htag.zero).bind fun J hj hJ hjt => ?_
  have hs' := hs.carry (he.trans hj)
  obtain ⟨K,hk,hK,hf⟩ := hs'.rep.factor hJ hs.tends
  obtain ⟨N⟩ := hf.normalized
  have hc : Values K (P.coeff ∘ s) := N.eval P.hc
  have hz : Values K (P.arg ∘ s) := (hk.reg hjt).values.mul hc
  have hunit : Reg K (fun t => f (s t) / P.A.tag (s t)) :=
    (hc.mul (hz.analytic (P.arg_limit.comp hs.tends) P.ha)).real
      ((hs.tends.eventually P.pair_eq).mono (fun _ he => he.symm))
  refine ⟨K,hk,hK,(htag.carry (hj.trans hk)).mul_unit hunit (mul_pos P.cp P.dp)
    (P.unit_limit.comp hs.tends) (.of_forall fun t => ?_)⟩
  exact (mul_div_cancel₀ _ (Real.exp_ne_zero _)).symm

end
end Dulac.Scales
