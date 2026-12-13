module

public import Dulac.Dynamics.NodeAxis

@[expose] public section

/-!
# The strong and weak directions of approach

An incident regular orbit either lies eventually on the strong
axis or stays on a weak side where its first coordinate contracts
toward the origin.
-/

namespace Dulac.SaddleNode

open Set Function Filter Surface
open scoped Topology

variable {X : Plane → Plane} {w B : Plane → ℝ} {k : ℕ} {P : Polynomial ℝ}
  {γ : ℝ → Plane}

theorem inbound (hm : ∀ᶠ p in 𝓝 0, Models X w k P B p) (hw : w 0 ≠ 0)
    (hP : P.eval 0 ≠ 0) (h : Approaches X atTop γ) :
    ∀ᶠ t in atTop, w 0 * (γ t).1^k < 0 ∨
      (γ t).1 = 0 ∧ (γ t).2 ≠ 0 ∧ w 0 * P.eval 0 < 0 := by
  have ht : Tendsto (w ∘ γ) atTop (𝓝 (w 0)) := hm.self_of_nhds.1.tendsto.comp h.1
  obtain ⟨T,hT⟩ := eventually_atTop.mp (h.2.and (h.1.eventually hm))
  have he : ∀ᶠ t in atTop, ∃ u > (0:ℝ), (γ t).1 = u * (γ T).1 := by
    filter_upwards [eventually_ge_atTop T] with t ht
    exact first_segment ht (fun s hs => ⟨(hT s hs.1).1.1,(hT s hs.1).2⟩)
  by_cases hn : (γ T).1 = 0
  · have hz : ∀ᶠ t in atTop, (γ t).1 = 0 ∧ (γ t).2 ≠ 0 := by
      filter_upwards [he,eventually_ge_atTop T] with t h₁ h₂
      obtain ⟨_,_,he⟩ := h₁
      rw [hn,mul_zero] at he
      refine ⟨he,fun he' => (hT t h₂).1.2 ?_⟩
      rw [(hT t h₂).2.axis he,he',mul_zero]
      rfl
    rcases (mul_ne_zero hw hP).lt_or_gt with ha | ha
    · exact hz.mono fun _ he => Or.inr ⟨he.1,he.2,ha⟩
    have hh : ∀ᶠ t in atTop, (γ t).2 = 0 := by
      apply Saddle.Coordinates.expanding_zero (z := fun s => (γ s).2)
        (continuous_snd.continuousAt.tendsto.comp h.1)
      filter_upwards [hz,eventually_ge_atTop T,(ht.mul_const _).eventually_const_lt ha] with t he h₂ h₃
      have hd := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hT t h₂).1.1
      rw [(hT t h₂).2.axis he.1] at hd
      exact ⟨_,h₃.le,hd⟩
    obtain ⟨_,h₁,h₂⟩ := (hz.and hh).exists
    exact (h₁.2 h₂).elim
  rcases (mul_ne_zero hw (pow_ne_zero k hn)).lt_or_gt with ha | ha
  · filter_upwards [he] with t he
    obtain ⟨u,hu,he⟩ := he
    left
    rw [he,mul_pow,mul_left_comm]
    exact mul_neg_of_pos_of_neg (pow_pos hu _) ha
  have hh : ∀ᶠ t in atTop, (γ t).1 = 0 := by
    apply Saddle.Coordinates.expanding_zero (z := fun s => (γ s).1)
      (continuous_fst.continuousAt.tendsto.comp h.1)
    filter_upwards [he,eventually_ge_atTop T,(ht.mul_const _).eventually_const_lt ha] with t he h₂ h₃
    have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hT t h₂).1.1
    refine ⟨w (γ t) * (γ t).1^k,?_,hd.congr_deriv (hT t h₂).2.first⟩
    obtain ⟨u,hu,he⟩ := he
    rw [he,mul_pow,mul_left_comm]
    exact (mul_pos (pow_pos hu _) h₃).le
  obtain ⟨_,⟨u,hu,h₁⟩,h₂⟩ := (he.and hh).exists
  exact (mul_ne_zero hu.ne' hn (h₁.symm.trans h₂)).elim

theorem outbound (hm : ∀ᶠ p in 𝓝 0, Models X w k P B p) (hw : w 0 * P.eval 0 < 0)
    (h : Approaches X atBot γ) : ∀ᶠ t in atBot, 0 < w 0 * (γ t).1^k := by
  have hn := mul_ne_zero_iff.mp hw.ne
  have ht := inbound (hm.mono fun _ h => h.neg) (neg_ne_zero.mpr hn.1) hn.2
    (h.reverse tendsto_neg_atTop_atBot)
  filter_upwards [tendsto_neg_atBot_atTop.eventually ht] with t ht'
  simp only [neg_neg,Pi.neg_apply,neg_mul,neg_lt_zero] at ht'
  exact ht'.resolve_right (fun hh => hw.not_gt hh.2.2)

end Dulac.SaddleNode
