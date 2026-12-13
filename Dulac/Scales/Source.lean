module

public import Dulac.Scales.Actions
public import Dulac.ReturnMap.PowerLetter

@[expose] public section

/-! # Retaining real powers and the logarithm of a transverse input -/

namespace Dulac.Scales

open Dulac.Algebra Dulac.ReturnMap Filter Function
open scoped Topology NNReal

noncomputable section

variable {G H : Graph} {f s : Germ}

structure Source (G : Graph) (s : Germ) : Prop where
  tends : Tendsto s right right
  log : Rep G (Real.log ∘ s)
  powers : ∀ a : ℝ, Rep G (fun t => s t ^ a)

theorem Source.rep (h : Source G s) : Rep G s := by simpa using h.powers 1

theorem Source.carry (h : Source G s) (e : Extends G H) : Source H s :=
  ⟨h.tends,e.rep h.log,fun a => e.rep (h.powers a)⟩

theorem Source.pos (h : Source G s) : ∀ᶠ t in right, 0 < s t := h.tends.eventually self_mem_nhdsWithin

theorem Source.zero (h : Source G s) : Tendsto s right (𝓝 0) := h.tends.mono_right nhdsWithin_le_nhds

theorem Rep.source (h : Rep G (Real.log ∘ f)) (hG : Anchored G) (ht : Tendsto f right right) :
    Achieves G (fun H => Source H f) := by
  obtain ⟨H,he,ha,hb⟩ := h.adjoin hG
  refine ⟨H,he,ha,ht,he.rep h,fun a => (hb a).congr ?_⟩
  filter_upwards [ht.eventually eventually_mem_nhdsWithin] with t hp
  simp only [comp_apply,Real.rpow_def_of_pos hp,mul_comm]

theorem Source.power (h : Source G s) {a : ℝ} (ha : 0 < a) : Source G (fun t => s t ^ a) := by
  refine ⟨(rpow_right ha).comp h.tends,(h.log.const_mul a).congr ?_,fun b =>
    (h.powers (a*b)).congr ?_⟩
  · filter_upwards [h.pos] with t ht
    exact (Real.log_rpow ht _).symm
  · filter_upwards [h.pos] with t ht
    exact Real.rpow_mul ht.le _ _

theorem Source.pow_log (h : Source G s) {a : ℝ} (ha : 0 < a) (hG : Anchored G) :
    Achieves G (fun H => Reg H (fun t => s t^a * Real.log (s t))) :=
  ((h.powers a).mul h.log).bounded hG ((pow_log_zero ha).comp h.tends)

theorem Source.mul_unit {u : Germ} {c : ℝ} (h : Source G s)
    (hu : Reg G u) (hc : 0 < c) (ht : Tendsto u right (𝓝 c))
    (he : f =ᶠ[right] s*u) : Source G f := by
  have hp : ∀ᶠ t in right, 0 < u t := ht.eventually (lt_mem_nhds hc)
  have hf : Tendsto f right right := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (h.zero.mul ht).congr' he.symm,?_⟩
    filter_upwards [he,h.pos,hp] with t he hs hu
    exact he.symm ▸ mul_pos hs hu
  refine ⟨hf,(h.log.add (hu.log ht hc).rep).congr ?_,
    fun a => ((h.powers a).mul (hu.rpow ht hc a).rep).congr ?_⟩
  · filter_upwards [he,h.pos,hp] with t he hs hu
    simp only [comp_apply,he,Pi.add_apply,Pi.mul_apply,Real.log_mul hs.ne' hu.ne']
  · filter_upwards [he,h.pos,hp] with t he hs hu
    simp only [he,Pi.mul_apply,Real.mul_rpow hs.le hu.le]

/-- Construction of the initial state. The first action is represented
by the inverse of the slow coordinate. -/
def initial : Graph where
  n := 1
  L := fun _ => level 2
  ordered := ⟨fun _ => level_tends _,fun h => (by omega)⟩

theorem initial_anchored : Anchored initial := by
  intro i hi
  have h : i.val < 1 := i.isLt
  omega

theorem exists_initial : ∃ G : Graph, Anchored G ∧ Source G id := by
  let i : Fin initial.n := ⟨0,Nat.zero_lt_one⟩
  have h : Rep initial (Real.log ∘ id) := ((initial.exps i 1).neg).congr (by
    filter_upwards [(level_tends 1).eventually_gt_atTop 0] with t ht
    change -Real.exp (1 * Real.log (ReturnMap.level 1 t)) = Real.log t
    rw [one_mul,Real.exp_log ht,level_one,neg_neg])
  obtain ⟨G,_,ha,hs⟩ := h.source initial_anchored tendsto_id
  exact ⟨G,ha,hs⟩

/-- Carry the logarithm and every power through a height-zero word. -/
def Realizes (f : Germ) : Prop :=
  ∀ G s, Anchored G → Source G s → Achieves G (fun H => Source H (f ∘ s))

theorem Realizes.chamber (h : Realizes f) : ChamberRepresentation f := by
  obtain ⟨G,ha,hs⟩ := exists_initial
  obtain ⟨H,he,_,hf⟩ := h G id ha hs
  exact (hf.rep.sub (he.rep hs.rep)).displacement

theorem Realizes.comp {g : Germ} (hf : Realizes f) (hg : Realizes g) : Realizes (f ∘ g) :=
  fun G s ha hs => (hg G s ha hs).bind fun H _ hb ht => hf H _ hb ht

end
end Dulac.Scales
