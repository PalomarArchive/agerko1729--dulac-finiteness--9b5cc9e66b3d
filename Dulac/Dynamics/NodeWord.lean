module

public import Dulac.Dynamics.NodeReflection
public import Dulac.SaddleNode.Preparation

@[expose] public section

/-!
# Local words at a saddle-node

Only an expanding weak side can have a confined passage from
a strong incoming tail. The four axis reflections reduce all
possible passages to the oriented rectangular case. Reversing
time handles a repelling strong direction.
-/

namespace Dulac.SaddleNode

open Set Function Filter Surface ReturnMap
open scoped Topology

variable {X : Plane → Plane} {w B : Plane → ℝ} {k : ℕ} {P : Polynomial ℝ}

theorem separated {W : Set Plane} {σ τ : ℝ → Plane}
    (hW : ∀ p ∈ W, Models X w k P B p)
    (hs : TransverseArc X σ) (ht : TransverseArc X τ)
    (hi : w 0 * (σ 0).1^k < 0) (ho : 0 < w 0 * (τ 0).1^k) :
    TwoWays X W σ τ := by
  have hc (η : ℝ → Plane) (hη : TransverseArc X η) :
      ContinuousAt (fun t => w 0 * (η t).1^k) 0 :=
    continuousAt_const.mul (hη.1.continuousAt.fst.pow k)
  have h : ∀ᶠ st in right ×ˢ right, ¬ Runs X W (σ st.1) (τ st.2) := by
    have h₁ := (hc σ hs).eventually_lt_const hi
    have h₂ := (hc τ ht).eventually_const_lt ho
    filter_upwards [tendsto_fst.eventually (h₁.filter_mono nhdsWithin_le_nhds),
      tendsto_snd.eventually (h₂.filter_mono nhdsWithin_le_nhds)] with st h₁ h₂ hrun
    obtain ⟨u,hu,he⟩ := first_runs hW hrun
    rw [he,mul_pow,mul_left_comm] at h₂
    exact h₂.not_gt (mul_neg_of_pos_of_neg (pow_pos hu _) h₁)
  have hempty : Described (fun _ _ => False) := ⟨[],by simp,Eventually.of_forall fun _ h => h.elim⟩
  exact ⟨hempty.mono h,hempty.mono ((tendsto_snd.prodMk tendsto_fst).eventually h)⟩

theorem negative_words (hrect : Rectangles) (hX : AnalyticAt ℝ X 0)
    (hm : ∀ᶠ p in 𝓝 0, Models X w k P B p) (hw : w 0 * P.eval 0 < 0)
    (hk : 0 < k) (hP : P.natDegree ≤ k) (hB : AnalyticAt ℝ B 0) :
    LocalWords X ∧ LocalWords (-X) := by
  classical
  let A := {D : Frame // 0 < D.a^k * w 0}
  choose S hV using fun D : A => D.val.rectangle hrect hX hm hw hk hP hB D.property
  let V := fun D : A => (hV D).some
  let W := {p | Models X w k P B p ∧ ∀ D : A, D.val.turn p ∈ (V D).U}
  have hW : W ∈ 𝓝 0 := by
    refine hm.and (eventually_all.mpr fun D => ?_)
    exact D.val.turn.continuous.continuousAt (by simpa only [map_zero] using (V D).origin)
  let I := {p ∈ W | w 0 * p.1^k < 0 ∨ p.1 = 0 ∧ p.2 ≠ 0}
  let O := {p ∈ W | 0 < w 0 * p.1^k ∧ ∀ D : A, 0 < (D.val.turn p).1 → (S D).I (D.val.turn p) = 0}
  have hn := mul_ne_zero_iff.mp hw.ne
  refine TwoWays.localWords (I := I) (O := O) hW ?_ ?_ ?_
  · intro γ ha
    filter_upwards [ha.1.eventually hW,inbound hm hn.1 hn.2 ha] with t ht he
    exact ⟨ht,he.imp_right fun hh => ⟨hh.1,hh.2.1⟩⟩
  · intro γ ha
    exact (ha.1.eventually hW).and ((outbound hm hw ha).and
      (eventually_all.mpr (fun D : A => (V D).tail_zero (ha.map D.val.turn))))
  intro σ τ hs ht ⟨hsW,hs'⟩ ⟨htW,ht',h₀⟩
  rcases hs' with hs' | ⟨hx,hy⟩
  · exact separated (fun _ h => h.1) hs ht hs' ht'
  have hne : (τ 0).1 ≠ 0 := by
    intro h
    simp [h,hk.ne'] at ht'
  obtain ⟨D,hd,hc⟩ := Frame.choose_signs hne hy
  let E : A := ⟨D,D.expanding hd ht'⟩
  have hN := (D.strong_neg hw E.property).ne
  have hpass := (V E).sector (hs.map D.turn) (ht.map D.turn) (hsW.2 E) (htW.2 E)
    (by simp [Frame.turn_apply,hx]) hc hd (h₀ E hd) hN
  refine hpass.mono (Eventually.of_forall fun _ hr => ?_)
  exact hr.image (f := D.turn) (fun _ h => h.2 E) (fun _ _ =>
    ⟨D.turn.toContinuousLinearMap,D.turn.hasFDerivAt,by simp [Frame.field,E]⟩)

theorem Semi.localWords {l : ℝ} (h : Semi X l) (hp : Rectangles) : LocalWords X := by
  obtain ⟨C,k,w,P,B,hk,hw,hw₀,hP,hP₀,hB,he⟩ := h.prepared
  have hm : ∀ᶠ p in 𝓝 0, Models (C.push X) w k P B p :=
    (hw.eventually_analyticAt.and he).mono fun _ h => ⟨h.1.continuousAt,h.2⟩
  apply LocalWords.of_change C
  have hX := (h.change C).analytic
  rcases (mul_ne_zero hw₀ hP₀).lt_or_gt with hn | hn
  · exact (negative_words hp hX hm hn hk hP hB).1
  have hneg : (-w) 0 * P.eval 0 < 0 := by simpa using hn
  simpa using (negative_words hp hX.neg (hm.mono fun _ h => h.neg) hneg hk hP hB).2

end Dulac.SaddleNode
