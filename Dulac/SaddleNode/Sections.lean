module

public import Dulac.SaddleNode.Integral

@[expose] public section

/-! # Transport between horizontal and vertical sections -/

open Filter Set Function Dulac.Saddle Dulac.Saddle.Axis
open scoped Topology ContDiff

noncomputable section
namespace Dulac.SaddleNode

variable {F : Point → Point} {l : ℝ}

open ReturnMap
namespace Fiber

variable {k : ℕ} {P : Polynomial ℝ} {B : Point → ℝ}
  (V : Fiber k P B) (H : Primitive k P) {t c d y : ℝ}

lemma equal_values (ht : 0 < t) (htd : t < d) (hd : d < V.r)
    (hm : MonotoneOn H.A.tag (Icc t d)) (hc : c ∈ Ioo 0 (V.s/4))
    (hy : y ∈ Ioo (-V.s) V.s) (he : (V.integral H).I (t,c) = (V.integral H).I (d,y)) :
    (V.integral H).J (t,c) = (V.integral H).J (d,y) := by
  let L := V.integral H
  have hc' : c ∈ Ioo (-V.s) V.s := by constructor <;> linarith [hc.1,hc.2,V.sp]
  have htr : t ∈ Ioo 0 V.r := ⟨ht,htd.trans hd⟩
  apply L.matching htr ⟨ht.trans htd,hd⟩ htd hc' hy he
  intro u hu
  have hu' : u ∈ Ioo 0 V.r := ⟨ht.trans_le hu.1,hu.2.trans_lt hd⟩
  let b := V.s * (3/4)
  have hb : 0 < b := mul_pos V.sp (by norm_num)
  have hsub : Icc (-b) b ⊆ Ioo (-V.s) V.s := by
    intro z hz
    dsimp only [b] at hz
    constructor <;> linarith [hz.1,hz.2,V.sp]
  have hL := abs_lt.mp (V.estimate (p := (u,-b)) ⟨hu',hsub ⟨le_rfl,neg_le_self hb.le⟩⟩)
  have hR := abs_lt.mp (V.estimate (p := (u,b)) ⟨hu',hsub ⟨neg_le_self hb.le,le_rfl⟩⟩)
  have hM := abs_lt.mp (V.estimate (p := (t,c)) ⟨htr,hc'⟩)
  have hb' : b = V.s * (3/4) := rfl
  have he₁ : (V.V (u,-b)).re ≤ -(V.s/2) := by linarith [hL.2,V.sp]
  have he₂ : V.s/2 ≤ (V.V (u,b)).re := by linarith [hR.1,V.sp]
  have he₃ : |(V.V (t,c)).re| ≤ V.s/2 := abs_le.mpr
    ⟨by linarith [hM.1,hc.1,V.sp],by linarith [hM.2,hc.2,V.sp]⟩
  have hM' : |L.I (t,c)| ≤ H.A.tag u * (V.s/2) := by
    rw [V.I_eq,abs_mul,abs_of_pos (H.tag_pos t)]
    exact mul_le_mul (hm ⟨le_rfl,htd.le⟩ hu hu.1) he₃ (abs_nonneg _) (H.tag_pos u).le
  have hh : L.I (t,c) ∈ Icc (L.I (u,-b)) (L.I (u,b)) := by
    have hi := abs_le.mp hM'
    constructor
    · rw [V.I_eq H (u,-b)]
      exact (mul_le_mul_of_nonneg_left he₁ (H.tag_pos _).le).trans (by simpa using hi.1)
    · rw [V.I_eq H (u,b)]
      exact hi.2.trans (mul_le_mul_of_nonneg_left he₂ (H.tag_pos _).le)
  have hcont : ContinuousOn (fun y => L.I (u,y)) (Icc (-b) b) :=
    fun _ hz => (L.rd hu' (hsub hz)).continuousAt.continuousWithinAt
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc (neg_le_self hb.le) hcont hh
  exact ⟨z,hsub hz,he⟩

lemma input (hc : c ∈ Ioo 0 V.s) (h₀ : P.eval 0 < 0) (ha : AnalyticAt ℝ B (0,c)) :
    IncreasingGerm (fun t => (V.integral H).I (t,c)) ∧
    ∀ᶠ t in right, AnalyticAt ℝ (fun t => (V.integral H).I (t,c)) t := by
  let L := V.integral H
  let f := fun t => L.I (t,c)
  have hf : Tendsto f right (𝓝 0) :=
    Complex.continuous_re.continuousAt.tendsto.comp (V.tends_source H hc)
  have hp : ∀ᶠ t in right, 0 < f t := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp (V.limit c hc)
    filter_upwards [h.eventually (Ioi_mem_nhds hc.1)] with t ht
    change 0 < (V.integral H).I (t,c)
    rw [V.I_eq]
    exact mul_pos (H.tag_pos _) ht
  have hG : ∀ᶠ t in right, (preparedField k P B (t,c)).2 < 0 := by
    have hP : AnalyticAt ℝ (fun t => P.eval t) 0 := analyticAt_id.aeval_polynomial P
    have hh : AnalyticAt ℝ (fun t => (preparedField k P B (t,c)).2) 0 :=
      (hP.mul analyticAt_const).add ((analyticAt_id.pow _).mul
        (ha.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl))
    have hn : (preparedField k P B (0,c)).2 < 0 := by
      simpa [preparedField] using (mul_neg_of_neg_of_pos h₀ hc.1)
    exact (hh.continuousAt.eventually_lt continuousAt_const hn).filter_mono nhdsWithin_le_nhds
  have h : ∀ᶠ t in right, AnalyticAt ℝ f t ∧ 0 < deriv f t := by
    filter_upwards [Ioo_mem_nhdsGT V.rp,hG] with t ht hn
    have hz : (t,c) ∈ region V.r V.s := ⟨ht,⟨(neg_neg_of_pos V.sp).trans hc.1,hc.2⟩⟩
    exact ⟨(L.real_analytic hz).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl,L.horizontal hz hn⟩
  obtain ⟨b,hb,hh⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp h
  exact ⟨⟨tendsto_nhdsWithin_iff.mpr ⟨hf,hp⟩,Ioo 0 b,Ioo_mem_nhdsGT hb,
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun _ ht => (hh ht).1.continuousAt.continuousWithinAt)
      (fun _ ht => (hh (interior_subset ht)).2)⟩,h.mono (fun _ ht => ht.1)⟩

end Fiber
end Dulac.SaddleNode
