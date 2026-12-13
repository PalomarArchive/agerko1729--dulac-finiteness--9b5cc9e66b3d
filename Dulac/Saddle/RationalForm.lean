module

public import Dulac.Saddle.Remainder
public import Dulac.Saddle.Laurent
public import Dulac.Periodic.Linearization

@[expose] public section

/-! # The two rational normal forms in a single analytic chart -/

noncomputable section

open Filter Set Topology

namespace Dulac.Saddle
open Axis

namespace Resonance

structure Data (ρ : Finite.Rational) where
  k : ℕ
  rank : 0 < k
  b : ℝ → ℝ
  hb : AnalyticAt ℝ b 0
  leading : b 0 ≠ 0
  f : Point → ℝ
  hf : AnalyticAt ℝ f 0

namespace Data
variable {ρ : Finite.Rational} (D : Data ρ)

def error (z : Point) := (Channel.base ρ z)^D.k * coefficient ρ D.k D.b D.f z

def divided (z : Point) :=
  -(Finite.term (ρ.p*D.k-1) (ρ.q*D.k-1) z * coefficient ρ D.k D.b D.f z) / ρ.val

lemma analytic_divided : AnalyticAt ℝ D.divided 0 :=
  ((Finite.analytic_term _ _ _).mul (coefficient_analytic _ _ _ _ D.hb D.hf)).neg.div
    analyticAt_const ρ.pos.ne'

lemma error_eq (z : Point) : -ρ.val*(z.1*z.2*D.divided z) = D.error z := by
  have hm (u : ℝ) (m : ℕ) (h : 0 < m) : u*u^(m-1) = u^m := by
    rw [←pow_succ',Nat.sub_add_cancel h]
  have h : z.1*z.2*Finite.term (ρ.p*D.k-1) (ρ.q*D.k-1) z = (Channel.base ρ z)^D.k := by
    unfold Channel.base
    rw [←ρ.term_mul]
    unfold Finite.term
    rw [mul_mul_mul_comm,hm _ _ (Nat.mul_pos ρ.pp D.rank),hm _ _ (Nat.mul_pos ρ.qp D.rank)]
  unfold divided error
  rw [←h]
  field_simp [ρ.pos.ne']

end Data
end Resonance

lemma Change.push_orbital {F X : Point → Point} (C D : Change) {u : Point → ℝ}
    (hu : ∀ᶠ p in 𝓝 0, 0 < u p ∧ C.push X p = u p • F p) :
    ∀ᶠ p in 𝓝 0, 0 < u (D.g p) ∧ (C.thenDo D).push X p = u (D.g p) • D.push F p := by
  filter_upwards [C.push_thenDo D X,D.tendsto_inv.eventually hu] with z hz he
  refine ⟨he.1,?_⟩
  rw [hz,Change.push,he.2,map_smul]
  rfl

theorem Diagonal.rational_form {X : Point → Point} {a b : ℝ} (h : Diagonal X a b)
    (ρ : Finite.Rational) (hρ : ρ.val = b/a) :
    ∃ (C : Change) (u g : Point → ℝ), AnalyticAt ℝ u 0 ∧ AnalyticAt ℝ g 0 ∧
      (g = (fun _ ↦ 0) ∨ ∃ D : Resonance.Data ρ, g = D.divided) ∧
      ∀ᶠ p in 𝓝 0, 0 < u p ∧ C.push X p = u p • (p.1,-ρ.val*p.2*(1+p.1*p.2*g p)) := by
  obtain ⟨A,u,g,hu,_,hg,he⟩ := h.prepare
  rw [←hρ] at he
  let F (z : Point) := (z.1,-ρ.val*z.2*(1+z.1*z.2*g z))
  have hF : AnalyticAt ℝ F 0 := analyticAt_fst.prod ((analyticAt_const.mul analyticAt_snd).mul
    (analyticAt_const.add ((analyticAt_fst.mul analyticAt_snd).mul hg)))
  have hx : ∀ᶠ z in 𝓝 0, (F z).1 = z.1 := Eventually.of_forall fun _ ↦ rfl
  obtain ⟨B⟩ := ρ.first (F := F) (u := fun _ ↦ 1) analyticAt_const zero_lt_one hg
    (Eventually.of_forall fun _ ↦ (one_smul _ _).symm)
  obtain ⟨c,hc⟩ := ρ.compatible B
  by_cases hn : ∃ i, c i ≠ 0
  · obtain ⟨C,k,b',f,hk,hb,h₀,hf,hh⟩ := ρ.first_remainder hx hc hn
    let D : Resonance.Data ρ := ⟨k,hk,b',hb,h₀,f,hf⟩
    refine ⟨A.thenDo C,u ∘ C.g,D.divided,hu.comp_of_eq C.analytic_inv C.zero_inv,
      D.analytic_divided,Or.inr ⟨D,rfl⟩,?_⟩
    filter_upwards [A.push_orbital (F := F) C he,hh] with z hz hh
    change C.push F z = (z.1,z.2*(-ρ.val+D.error z)) at hh
    refine ⟨hz.1,?_⟩
    rw [hz.2,hh,←D.error_eq z]
    dsimp only [Function.comp_apply]
    congr 2
    ring
  · push Not at hn
    have hzero (k : ℕ) : ρ.retained c k = fun _ ↦ 0 := by
      funext z; simp [Finite.Rational.retained,hn]
    simp only [hzero] at hc
    obtain ⟨C,hh⟩ := Finite.Rational.linearize hc hF hx
    refine ⟨A.thenDo C,u ∘ C.g,fun _ ↦ 0,hu.comp_of_eq C.analytic_inv C.zero_inv,
      analyticAt_const,Or.inl rfl,?_⟩
    filter_upwards [A.push_orbital (F := F) C he,hh] with z hz hh
    simpa only [Function.comp_apply,mul_zero,add_zero,mul_one,hh] using hz

end Dulac.Saddle
