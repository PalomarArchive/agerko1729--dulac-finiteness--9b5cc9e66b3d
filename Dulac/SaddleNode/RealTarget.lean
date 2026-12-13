module

public import Dulac.SaddleNode.Sections

@[expose] public section

/-! # The real transverse marking and its complex value -/

open Filter Set Function Dulac.Saddle Dulac.Saddle.Axis
open scoped Topology ContDiff

noncomputable section
namespace Dulac.SaddleNode

variable {F : Point → Point} {l : ℝ}

open ReturnMap

lemma Integral.target {r s d y : ℝ} (L : Integral F r s) (hd : d ∈ Ioo 0 r)
    (hy : y ∈ Ioo (-s) s) (hz : L.I (d,y) = 0) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ IncreasingGerm g ∧
      ∀ᶠ t in 𝓝 0, y + g t ∈ Ioo (-s) s ∧ L.I (d,y+g t) = t := by
  let f := fun z => L.I (d,y+z)
  have hp : (d,y) ∈ region r s := ⟨hd,hy⟩
  have hf : AnalyticAt ℝ f 0 := (L.real_analytic hp).comp_of_eq
    (analyticAt_const.prod (analyticAt_const.add analyticAt_id)) (by simp)
  have h₀ : f 0 = 0 := by simpa [f]
  have hpos : 0 < deriv f 0 := by
    have h := ((L.rd hd hy).comp_of_eq 0 ((hasDerivAt_id (0:ℝ)).const_add y) (by simp)).deriv
    change deriv f 0 = _ at h
    rw [h,mul_one,L.diff hp]
    exact L.vp _ hp
  let K := fun p : Point => f p.2 - p.1
  have ha : AnalyticAt ℝ K (0,0) := (hf.comp_of_eq analyticAt_snd rfl).sub analyticAt_fst
  have hn : deriv (fun t => K (0,t)) 0 ≠ 0 := by simpa [K] using hpos.ne'
  obtain ⟨g,hg₀,hg,he,_⟩ := analytic_event ha hn
  have hr : f ∘ g =ᶠ[𝓝 0] id := he.mono fun _ ht => sub_eq_zero.mp (by simpa [K,h₀] using ht)
  have hh := (hf.differentiableAt.hasDerivAt.comp_of_eq 0 hg.differentiableAt.hasDerivAt
    hg₀.symm).unique ((hasDerivAt_id _).congr_of_eventuallyEq hr)
  have hpos' : 0 < deriv g 0 := pos_of_mul_pos_right (by rw [hh]; exact zero_lt_one) hpos.le
  have hreg : Regular g := ⟨g,hg,hg₀,hpos',.rfl⟩
  have ht : Tendsto (fun t => y+g t) (𝓝 0) (𝓝 y) := by
    simpa [hg₀] using hg.continuousAt.tendsto.const_add y
  exact ⟨g,hg,hreg.inc,inter_mem (ht (isOpen_Ioo.mem_nhds hy)) hr⟩

theorem Fiber.transfer {k : ℕ} {P : Polynomial ℝ} {B : Point → ℝ} (V : Fiber k P B)
    (H : Primitive k P) {c d y : ℝ} (hc : c ∈ Ioo 0 (V.s/4)) (hd : d ∈ Ioo 0 V.r)
    (hy : y ∈ Ioo (-V.s) V.s) (hz : (V.integral H).I (d,y) = 0)
    (h₀ : P.eval 0 < 0) (ha : AnalyticAt ℝ B (0,c)) (hm : MonotoneOn H.A.tag (Ioc 0 d)) :
    ∃ f : ℝ → ℝ, IncreasingGerm f ∧ (∀ᶠ t in right, ContinuousAt f t) ∧
      ∀ᶠ t in right, y+f t ∈ Ioo (-V.s) V.s ∧
        (V.integral H).J (t,c) = (V.integral H).J (d,y+f t) := by
  let L := V.integral H
  obtain ⟨g,hg,hi,he⟩ := L.target hd hy hz
  have hc' : c ∈ Ioo 0 V.s := ⟨hc.1,by linarith [hc.2,V.sp]⟩
  obtain ⟨hj,hj'⟩ := V.input H hc' h₀ ha
  have ht := hj.tends.mono_right nhdsWithin_le_nhds
  refine ⟨_,hi.comp hj,?_,?_⟩
  · filter_upwards [ht.eventually hg.eventually_analyticAt,hj'] with t hg hj
    exact (hg.comp_of_eq hj rfl).continuousAt
  · filter_upwards [ht.eventually he,Ioo_mem_nhdsGT hd.1] with t he htd
    exact ⟨he.1,V.equal_values H htd.1 htd.2 hd.2 (hm.mono fun _ hu =>
      ⟨htd.1.trans_le hu.1,hu.2⟩) hc he.1 he.2.symm⟩

end Dulac.SaddleNode
