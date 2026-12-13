module

public import Dulac.SaddleNode.RealTarget
public import Dulac.SaddleNode.Target
public import Dulac.ReturnMap.GermInverse

@[expose] public section

/-! # Recovering a real transition from two complex factors -/

open Filter Set Function Dulac.Saddle Dulac.Saddle.Axis
open scoped Topology ContDiff

noncomputable section
namespace Dulac.SaddleNode

variable {F : Point → Point} {l : ℝ}

open ReturnMap

lemma real_limit {u : ℝ → ℝ} {z : ℂ} (ht : Tendsto (fun t => (u t : ℂ)) right (𝓝 z))
    (hp : ∀ᶠ t in right, 0 < u t) (hn : z ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ z = d := by
  have hh : Tendsto u right (𝓝 z.re) := Complex.continuous_re.continuousAt.tendsto.comp ht
  have he : z = z.re := tendsto_nhds_unique ht (Complex.continuous_ofReal.continuousAt.tendsto.comp hh)
  have h₀ : z.re ≠ 0 := fun hz => hn (he.trans (by simp [hz]))
  exact ⟨z.re,lt_of_le_of_ne (ge_of_tendsto hh (hp.mono fun _ h => h.le)) h₀.symm,he⟩

namespace Fiber

variable {k : ℕ} {P : Polynomial ℝ} {B : Point → ℝ} (V : Fiber k P B) (H : Primitive k P)

lemma paired {c d y : ℝ} (hc : c ∈ Ioo 0 V.s) (hd : d ∈ Ioo 0 V.r)
    (hy : y ∈ Ioo (-V.s) V.s) {f : ℝ → ℝ} (ht : Tendsto f right right)
    (he : ∀ᶠ t in right, (V.integral H).J (t,c) = (V.integral H).J (d,y+f t)) :
    Nonempty (Paired f) := by
  let L := V.integral H
  let u (x : ℝ) := L.J (d,y+x)
  have hp : (d,y) ∈ region V.r V.s := ⟨hd,hy⟩
  have hu : AnalyticAt ℝ u 0 := (L.analytic _ hp).comp_of_eq
    (analyticAt_const.prod (analyticAt_const.add analyticAt_id)) (by simp)
  have ht' := ht.mono_right nhdsWithin_le_nhds
  have hJ := V.tends_source H hc
  have hz : u 0 = 0 := tendsto_nhds_unique (hu.continuousAt.tendsto.comp ht') (hJ.congr' he)
  have hd' : HasDerivAt u (fderiv ℝ L.J (d,y) (0,1)) 0 := by
    have hh : HasDerivAt (fun x : ℝ => (d,y+x)) (0,1) 0 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).const_add y)
    exact (show HasFDerivAt L.J (fderiv ℝ L.J (d,y)) (d,y+0) by
      rw [add_zero]; exact (L.analytic _ hp).differentiableAt.hasFDerivAt).comp_hasDerivAt
        (f := fun x => (d,y+x)) 0 hh
  have hn : deriv u 0 ≠ 0 := by
    rw [hd'.deriv]
    intro he
    have h := L.vp _ hp
    simp [he] at h
  obtain ⟨G,hG,hGn,hGe⟩ := inverse_unit hu hz hn
  have eqn : ∀ᶠ t in right, (f t : ℂ) = L.J (t,c) * G (L.J (t,c)) := by
    filter_upwards [he,ht'.eventually hGe] with t he hg
    rw [he]
    exact hg
  have hh : Tendsto (fun t => ((f t / H.A.tag t / c : ℝ) : ℂ)) right (𝓝 (G 0)) := by
    have ha := ((V.limit c hc).mul (hG.continuousAt.tendsto.comp hJ)).div_const (c:ℂ)
    rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hc.1.ne')] at ha
    refine ha.congr' ?_
    filter_upwards [eqn] with t he
    simp only [Complex.ofReal_div,he,comp_apply]
    rw [V.J_eq H (t,c),mul_assoc,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (H.tag_pos t).ne')]
  have hp : ∀ᶠ t in right, 0 < f t / H.A.tag t / c := by
    filter_upwards [ht.eventually eventually_mem_nhdsWithin] with t ht
    exact div_pos (div_pos ht (H.tag_pos _)) hc.1
  obtain ⟨a,ha,he⟩ := real_limit hh hp hGn
  have ht₁ : Tendsto (fun x : Algebra.Point 1 => x 0) (Algebra.orthant 1) right :=
    tendsto_nhdsWithin_iff.mpr ⟨Algebra.tendsto_coord _,(Algebra.eventually_pos 1).mono fun _ h => h 0⟩
  exact ⟨⟨H.A,_,V.chamber c hc,c,hc.1,(V.limit c hc).comp ht₁,G,hG,a,ha,he,eqn⟩⟩

theorem passage (hk : 0 < k) (hP : P.natDegree ≤ k) (h₀ : P.eval 0 < 0)
    (ha : AnalyticAt ℝ B 0) (V : Fiber k P B) : Nonempty (Passage k P B) := by
  obtain ⟨A,hA⟩ := exists_action hk hP h₀
  let H : Primitive k P := ⟨A,hA⟩
  let L := V.integral H
  obtain ⟨a,hap,hm⟩ := H.monotone h₀
  obtain ⟨b,hbp,hb⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp
    ((vertical.eventually ha.eventually_analyticAt).filter_mono nhdsWithin_le_nhds)
  let r := min V.r a
  let s := min (V.s/4) b
  have hr : Ioo 0 r ⊆ Ioo 0 V.r := Ioo_subset_Ioo le_rfl (min_le_left _ _)
  have hs : s ≤ V.s := (min_le_left _ _).trans (by linarith [V.sp])
  have hs' : Ioo (-s) s ⊆ Ioo (-V.s) V.s := Ioo_subset_Ioo (neg_le_neg hs) hs
  have hsub : region r s ⊆ region V.r V.s := fun _ hp => ⟨hr hp.1,hs' hp.2⟩
  refine ⟨⟨r,s,lt_min V.rp hap,lt_min (by linarith [V.sp]) hbp,L.I,
    fun _ hp => (L.real_analytic (hsub hp)).differentiableAt,fun _ hp => L.ri (hsub hp),
    (V.tends H).mono_left (nhdsWithin_mono _ hsub),?_⟩⟩
  intro c hc d hd y hy hz
  obtain ⟨f,hi,hf,he⟩ := V.transfer H ⟨hc.1,hc.2.trans_le (min_le_left _ _)⟩ (hr hd)
    (hs' hy) hz h₀ (hb ⟨hc.1,hc.2.trans_le (min_le_right _ _)⟩)
    (hm.mono fun _ hu => ⟨hu.1,hu.2.trans_lt (hd.2.trans_le (min_le_right _ _))⟩)
  obtain ⟨Q⟩ := V.paired H ⟨hc.1,hc.2.trans_le hs⟩ (hr hd) (hs' hy) hi.tends (he.mono fun _ h => h.2)
  obtain ⟨l,m,hl,hl',hm,he'⟩ := Q.letters hi hf
  refine ⟨l,m,hl',hm,he',?_⟩
  rw [hl]
  filter_upwards [he] with t ht z hz he
  exact (L.mono (hr hd)).injOn (hs' hz) ht.1 (he.symm.trans (congrArg Complex.re ht.2))

end Fiber
end Dulac.SaddleNode
