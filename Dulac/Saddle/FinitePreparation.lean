module

public import Dulac.Saddle.DulacBlocks
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section

/-! # Finite Dulac preparation of a rational saddle, Lemma 2.13 -/

noncomputable section

open Set Filter Topology

namespace Dulac.Saddle
open Axis Dulac.Saddle.Finite

def Change.identity : Change where
  f := id
  g := id
  analytic := analyticAt_id
  analytic_inv := analyticAt_id
  zero := rfl
  zero_inv := rfl
  hd := hasFDerivAt_id _
  hd_inv := hasFDerivAt_id _
  left := Eventually.of_forall fun _ ↦ rfl
  right := Eventually.of_forall fun _ ↦ rfl

lemma Change.identity_push (F : Point → Point) : identity.push F = F := by
  funext z; simp [push,identity]

namespace Finite

theorem rational_of_pos {ρ : ℝ} (hp : 0 < ρ) (hn : ¬Irrational ρ) :
    ∃ r : Rational, r.val = ρ := by
  obtain ⟨q,rfl⟩ := exists_rat_of_not_irrational hn
  have hq : 0 < q := by exact_mod_cast hp
  have h := Rat.num_pos.mpr hq
  refine ⟨⟨q.num.natAbs,q.den,Int.natAbs_pos.mpr h.ne',q.den_pos,q.reduced⟩,?_⟩
  change (q.num.natAbs:ℝ)/q.den = (q:ℝ)
  rw [Rat.cast_def,Nat.cast_natAbs,abs_of_pos]
  exact_mod_cast h

theorem Rational.first {F : Point → Point} {u g : Point → ℝ} (r : Rational)
    (hu : AnalyticAt ℝ u 0) (hp : 0 < u 0) (hg : AnalyticAt ℝ g 0)
    (he : ∀ᶠ z in 𝓝 0, F z = u z • (z.1,-r.val*z.2*(1+z.1*z.2*g z))) :
    Nonempty (Block F r.val (fun _ ↦ 0) 1 1) := by
  refine ⟨⟨by omega,by omega,Terms.zero,Change.identity,Eventually.of_forall (fun _ ↦ ⟨rfl,Iff.rfl⟩),
    u,fun z ↦ -r.val*g z,hu,analyticAt_const.mul hg,hp,?_⟩⟩
  rw [Change.identity_push]
  filter_upwards [he] with z hz
  rw [hz]
  congr 1
  unfold velocity slope term
  dsimp only
  congr 1
  ring

end Finite

/-- In the common separatrix chart `C`, every truncation admits a
further change preserving the positively oriented axes. The coefficient
at the ℓ-th resonance is indexed by ℓ−1. -/
theorem Diagonal.finite_blocks {F : Point → Point} {a b : ℝ} (h : Diagonal F a b)
    (r : Rational) (hr : b/a = r.val) :
    ∃ (C : Change) (c : ℕ → ℝ), ∀ M : ℕ,
      Nonempty (Block (C.push F) r.val (r.retained c M) (r.p*(M+1)) (r.q*(M+1))) := by
  obtain ⟨C,u,g,hu,h₀,hg,he⟩ := h.prepare
  rw [hr] at he
  obtain ⟨B⟩ := r.first hu (h.apos.trans_eq h₀.symm) hg (he.mono fun _ hz ↦ hz.2)
  exact ⟨C,r.compatible B⟩

/-- The compatible constants and the full rectangular remainder in
equation (2.10). The analytic speed is positive near zero. -/
theorem Diagonal.finite_preparation {F : Point → Point} {a b : ℝ} (h : Diagonal F a b)
    (r : Rational) (hr : b/a = r.val) :
    ∃ c : ℕ → ℝ, ∀ M : ℕ, ∃ (C : Change) (u R : Point → ℝ),
      AnalyticAt ℝ u 0 ∧ AnalyticAt ℝ R 0 ∧
        ∀ᶠ z in 𝓝 (0:Point), let w := z.1^r.p * z.2^r.q
          0 < u z ∧ C.push F z = u z •
            (z.1,z.2 * (-r.val + (∑ i ∈ Finset.range M, c i * w^(i+1)) + w^(M+1)*R z)) := by
  obtain ⟨C,c,hc⟩ := h.finite_blocks r hr
  refine ⟨c,fun M ↦ ?_⟩
  obtain ⟨B⟩ := hc M
  have hp : ∀ᶠ z in 𝓝 0, 0 < B.u z := continuousAt_const.eventually_lt B.hu.continuousAt B.pos
  refine ⟨C.thenDo B.C,B.u,B.r,B.hu,B.hr,?_⟩
  filter_upwards [hp,B.eqn,C.push_thenDo B.C F] with z hp' he' hh
  refine ⟨hp',?_⟩
  rw [hh,he',velocity,Finite.slope,r.term_mul]
  rfl

/-- From the first nonzero constant one obtains the nonzero analytic
coefficient of the monomial power in equation (2.13). -/
theorem Finite.Rational.first_nonzero {F : Point → Point} (r : Rational) {c : ℕ → ℝ}
    (hc : ∀ M : ℕ, Nonempty (Block F r.val (r.retained c M) (r.p*(M+1)) (r.q*(M+1))))
    (hn : ∃ i, c i ≠ 0) :
    ∃ (k : ℕ) (C : Change) (u g : Point → ℝ), 0 < k ∧ AnalyticAt ℝ u 0 ∧
      AnalyticAt ℝ g 0 ∧ g 0 ≠ 0 ∧ ∀ᶠ z in 𝓝 (0:Point), 0 < u z ∧
        C.push F z = u z • (z.1,-r.val*z.2*(1+(term r.p r.q z)^k*g z)) := by
  classical
  let i := Nat.find hn
  obtain ⟨B⟩ := hc (i+1)
  have hP (z : Point) : r.retained c (i+1) z = c i * term r.p r.q z ^ (i+1) := by
    unfold retained
    rw [Finset.sum_range_succ,Finset.sum_eq_zero,zero_add]
    intro j hj
    have h : c j = 0 := not_ne_iff.mp (Nat.find_min hn (Finset.mem_range.mp hj))
    rw [h,zero_mul]
  let g (z : Point) := -(c i + term r.p r.q z * B.r z) / r.val
  have hg : AnalyticAt ℝ g 0 :=
    (analyticAt_const.add ((analytic_term _ _ _).mul B.hr)).neg.div analyticAt_const r.pos.ne'
  have h₀ : g 0 ≠ 0 := by
    unfold g
    rw [show term r.p r.q 0 = 0 from term_x_zero r.pp r.q 0,zero_mul,add_zero]
    exact div_ne_zero (neg_ne_zero.mpr (Nat.find_spec hn)) r.pos.ne'
  have hp : ∀ᶠ z in 𝓝 0, 0 < B.u z := continuousAt_const.eventually_lt B.hu.continuousAt B.pos
  refine ⟨i+1,B.C,B.u,g,by omega,B.hu,hg,h₀,?_⟩
  filter_upwards [B.eqn,hp] with z he hp'
  refine ⟨hp',?_⟩
  rw [he,velocity,Finite.slope,r.term_mul,hP,pow_succ _ (i+1)]
  congr 2
  unfold g
  field_simp [r.pos.ne']
  ring

end Dulac.Saddle
