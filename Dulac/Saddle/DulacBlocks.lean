module

public import Dulac.Saddle.DulacEdges

@[expose] public section

/-! # Compatible resonant coefficients for all rectangular truncations -/

noncomputable section

open Set Filter Topology

namespace Dulac.Saddle.Finite
open Axis

variable {F : Point → Point} {P : Point → ℝ}

private lemma advance {ρ : ℝ} (hp : 0 < ρ) {M N : ℕ} (hM : (M:ℝ) = N*ρ)
    {m n : ℕ} (B : Block F ρ P m n) (hm : m ≤ M) (hn : n ≤ N)
    (he : ∀ i j : ℕ, m ≤ i → i ≤ M → n ≤ j → j ≤ N → (i:ℝ) = j*ρ → i = M ∧ j = N) :
    Nonempty (Block F ρ P M N) := by
  rcases lt_trichotomy (m:ℝ) (n*ρ) with h | h | h
  · have hi : m < M := by
      have hh : (n:ℝ) ≤ N := by exact_mod_cast hn
      have : (m:ℝ) < M := h.trans_le ((mul_le_mul_of_nonneg_right hh hp.le).trans_eq hM.symm)
      exact_mod_cast this
    obtain ⟨B'⟩ := B.grow_x hp h.le (fun v ↦ (h.ne v).elim)
    exact advance hp hM B' hi hn (fun i j h₁ ↦ he i j (by omega))
  · obtain ⟨rfl,rfl⟩ := he m n le_rfl hm le_rfl hn h
    exact ⟨B⟩
  · have hi : n < N := by
      have hh : (m:ℝ) ≤ M := by exact_mod_cast hm
      have : (n:ℝ) < N := (mul_lt_mul_iff_left₀ hp).mp (h.trans_le (hh.trans_eq hM))
      exact_mod_cast this
    obtain ⟨B'⟩ := B.grow_y h
    exact advance hp hM B' hm hi (fun i j h₁ h₂ h₃ ↦ he i j h₁ h₂ (by omega))
termination_by M - m + (N - n)

structure Rational where
  p : ℕ
  q : ℕ
  pp : 0 < p
  qp : 0 < q
  coprime : Nat.Coprime p q

namespace Rational
variable (r : Rational)

def val : ℝ := (r.p:ℝ) / r.q

lemma pos : 0 < r.val := div_pos (Nat.cast_pos.mpr r.pp) (Nat.cast_pos.mpr r.qp)

lemma resonance (k : ℕ) : ((r.p*k:ℕ):ℝ) = (r.q*k:ℕ)*r.val := by
  have hn : (r.q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.qp.ne'
  unfold val
  push_cast
  field_simp

lemma resonant {i j : ℕ} (he : (i:ℝ) = j*r.val) : ∃ k : ℕ, i = r.p*k ∧ j = r.q*k := by
  have hn : (r.q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.qp.ne'
  have hh : r.q*i = r.p*j := by
    have hi : (r.q:ℝ)*i = (r.p:ℝ)*j := by rw [he]; unfold val; field_simp
    exact_mod_cast hi
  obtain ⟨k,hk⟩ := r.coprime.dvd_of_dvd_mul_left (show r.p ∣ r.q*i by rw [hh]; simp)
  refine ⟨k,hk,?_⟩
  apply Nat.eq_of_mul_eq_mul_left r.pp
  rw [←hh,hk,mul_left_comm]

lemma reach (k : ℕ) {m n : ℕ} (B : Block F r.val P m n)
    (hi : r.p*k < m) (hm : m ≤ r.p*(k+1)) (hn : n ≤ r.q*(k+1)) :
    Nonempty (Block F r.val P (r.p*(k+1)) (r.q*(k+1))) := by
  apply advance r.pos (r.resonance (k+1)) B hm hn
  intro i j h₁ h₂ _ _ he
  obtain ⟨l,rfl,rfl⟩ := r.resonant he
  have h₃ := (mul_lt_mul_iff_right₀ r.pp).mp (hi.trans_le h₁)
  have h₄ := (mul_le_mul_iff_right₀ r.pp).mp h₂
  have : l = k+1 := by omega
  simp [this]

def Corner (F : Point → Point) (k : ℕ) :=
  Σ P : Point → ℝ, Block F r.val P (r.p*(k+1)) (r.q*(k+1))

def next {k : ℕ} (s : r.Corner F k) : r.Corner F (k+1) := by
  let B := s.2.retain (s.2.r 0)
  have h : B.r 0 = 0 := sub_self _
  let C := Classical.choice (B.grow_x r.pos (r.resonance (k+1)).le (fun _ ↦ h))
  exact ⟨_,Classical.choice (r.reach (k+1) C (by omega)
    (by rw [Nat.mul_succ r.p (k+1)]; exact Nat.add_le_add_left r.pp _) (Nat.mul_le_mul_left _ (by omega)))⟩

lemma next_terms {k : ℕ} (s : r.Corner F k) (z : Point) :
    (r.next s).1 z = s.1 z + s.2.r 0 * term (r.p*(k+1)) (r.q*(k+1)) z := rfl

def chain (s : r.Corner F 0) : (k : ℕ) → r.Corner F k
  | 0 => s
  | k+1 => r.next (chain s k)

def retained (c : ℕ → ℝ) (k : ℕ) (z : Point) :=
  ∑ i ∈ Finset.range k, c i * (term r.p r.q z)^(i+1)

lemma term_mul (z : Point) (k : ℕ) :
    term (r.p*k) (r.q*k) z = (term r.p r.q z)^k := by simp [term,pow_mul,mul_pow]

/-- The same infinite list of real numbers works for every truncation order. -/
theorem compatible (B : Block F r.val (fun _ ↦ 0) 1 1) :
    ∃ c : ℕ → ℝ, ∀ k : ℕ, Nonempty (Block F r.val (r.retained c k) (r.p*(k+1)) (r.q*(k+1))) := by
  obtain ⟨B'⟩ := r.reach 0 B (by simp) (by simpa only [zero_add,mul_one] using (show 1 ≤ r.p from r.pp)) (by simpa only [zero_add,mul_one] using (show 1 ≤ r.q from r.qp))
  let s : r.Corner F 0 := ⟨_,B'⟩
  let c (i : ℕ) := (r.chain s i).2.r 0
  have he (k : ℕ) : (r.chain s k).1 = r.retained c k := by
    induction k with
    | zero => funext z; simp [chain,s,retained]
    | succ k ih =>
      funext z
      rw [chain,next_terms,term_mul]
      change (r.chain s k).1 z + c k * _ = _
      rw [ih,retained,retained,Finset.sum_range_succ]
  refine ⟨c,fun k ↦ ?_⟩
  rw [←he]
  exact ⟨(r.chain s k).2⟩

end Rational

end Dulac.Saddle.Finite
