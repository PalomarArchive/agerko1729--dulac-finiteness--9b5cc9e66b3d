module

public import Dulac.Resolution.Tree
public import Dulac.Geometry.Charts

@[expose] public section

/-!
# Termination of local polynomial blow-ups

We induct on the multiplicity along a marked axis, then on the
elimination bound for its normal coordinate. At the same bounds we
prove the invariant case before the transverse case. There is one
exceptional corner, treated in `corner`.

The conclusion is a local tree with nonnilpotent terminal singularities.
It does not assert the stronger nonresonance conclusion of complex
Seidenberg reduction or construct a global resolved surface.
-/

namespace Dulac.Resolution

open Set MvPolynomial
open Dulac.Geometry (v2)

noncomputable section

private def InvariantCase (m n : ℕ) : Prop :=
  ∀ {p q : Poly}, (zeros p q).Finite → Bound p q n → Inv p q m → Resolved p q

private def TransverseCase (m n : ℕ) : Prop :=
  ∀ {p q : Poly}, (zeros p q).Finite → Bound p q n → Small (restriction p) m → Resolved p q

private def Cases (m n : ℕ) := InvariantCase m n ∧ TransverseCase m n

private theorem from_cases {m : ℕ} (hm : ∀ n, Cases m n)
    {p q : Poly} (hZ : (zeros p q).Finite) (h : Inv p q m ∨ Small (restriction p) m) :
    Resolved p q := by
  obtain ⟨n,hb⟩ := exists_bound hZ
  exact h.elim ((hm n).1 hZ hb) ((hm n).2 hZ hb)

private theorem resolve_invariant (m n : ℕ) (hM : ∀ j < m, ∀ k, Cases j k)
    (hN : ∀ k < n, Cases m k) : InvariantCase m n := by
  intro p q hZ hb hi
  by_cases hz : (0,0) ∈ zeros p q
  swap
  · exact .regular hz
  by_cases he : Inv p q 0
  · exact .elementary he
  have hm : 0 < m := by
    by_contra! hh
    exact he (hi.mono hh)
  have hn := hb.pos hz
  obtain ⟨h⟩ := exists_initial hZ hz
  have hlo := h.pos
  have hhi := hi.order_le h
  obtain ⟨A⟩ := h.chart_exists
  obtain ⟨B⟩ := h.swap.chart_exists
  have hB := B.trans.finite (finite_flip hZ)
  refine .blow h A B hz hZ ?_ ?_
  · intro a ha
    have ht := A.trans.translate a
    have hA := ht.finite hZ
    by_cases hr : restriction h.angular = 0
    · have hk : 1 ≤ h.power := by simp [Initial.power, hr]; omega
      apply (hN (n-1) (by omega)).2 hA (hb.transform ht hk hn)
      rw [A.radial hr]
      exact (h.dicritical_bound a hr).mono (by omega)
    · obtain ⟨hp,hq⟩ := A.invariant hr
      have hk : 1 ≤ h.power := by
        have h1 : h.n ≠ 1 := by
          intro e
          have ha' : v2 A.s 0 a = 0 := ha.2
          rw [hq] at ha'
          exact h.angular_constant hi he e _ ha'
        simp [Initial.power, hr]; omega
      apply (hN (n-1) (by omega)).1 hA (hb.transform ht hk hn)
      rw [hp,hq]
      exact (h.nondicritical_inv a hr hi.restrict).mono (by omega)
  · have hr := hi.retain B.trans
    rw [h.power_swap] at hr
    by_cases hk : 0 < h.power
    · exact .exchange (from_cases (hM _ (by omega : m-h.power < m))
        (finite_flip hB) (.inl hr))
    have hk0 : h.power = 0 := by omega
    have h1 : h.n = 1 := by
      unfold Initial.power at hk0
      split_ifs at hk0 <;> omega
    obtain ⟨f,g,c,hc,hp,hq,hf,hg⟩ := h.vertical_one hi he h1 B
    have hi' : Inv B.r B.s 1 :=
      ⟨f,hp,.inl ⟨1,le_rfl,by simpa [hf] using hc⟩⟩
    rcases eq_or_lt_of_le (show 1 ≤ m by omega) with e | e
    · exact corner hc hp hq hf hg hB (hr.mono (by omega))
    · exact from_cases (hM 1 e) hB (.inl hi')

private theorem resolve_transverse (m n : ℕ) (hM : ∀ j < m, ∀ k, Cases j k)
    (hi : InvariantCase m n) : TransverseCase m n := by
  intro p q hZ hb hp
  by_cases hz : (0,0) ∈ zeros p q
  swap
  · exact .regular hz
  obtain ⟨h⟩ := exists_initial hZ hz
  have hlo := h.pos
  have hhi := h.P.order_le hp
  obtain ⟨A⟩ := h.chart_exists
  obtain ⟨B⟩ := h.swap.chart_exists
  refine .blow h A B hz hZ ?_ ?_
  · intro a _
    have ht := A.trans.translate a
    have hA := ht.finite hZ
    by_cases hr : restriction h.angular = 0
    · refine from_cases (hM _ (by omega : h.n-1 < m)) hA (.inr ?_)
      rw [A.radial hr]
      exact h.dicritical_bound a hr
    · have ht' : Bound (shift A.r a) (shift A.s a) n := by
        simpa only [Nat.sub_zero] using hb.transform ht (j := 0) (Nat.zero_le _) (Nat.zero_le _)
      apply hi hA ht'
      obtain ⟨hr',hs'⟩ := A.invariant hr
      rw [hr',hs']
      exact (h.nondicritical_bound a hr).mono hhi
  · have hB := B.trans.finite (finite_flip hZ)
    have hn : h.swap.n = h.n := rfl
    by_cases hr : restriction h.swap.angular = 0
    · refine from_cases (hM _ (by omega : h.swap.n-1 < m)) hB (.inr ?_)
      rw [B.radial hr]
      simpa using h.swap.dicritical_bound 0 hr
    · obtain ⟨hr',hs'⟩ := B.invariant hr
      rcases lt_or_eq_of_le hhi with hlt | he
      · refine from_cases (hM h.swap.n (by omega)) hB (.inl ?_)
        rw [hr',hs']
        simpa using h.swap.nondicritical_bound 0 hr
      · apply Resolved.regular
        intro hz'
        have hq : v2 B.s 0 0 = 0 := hz'.2
        rw [hs'] at hq
        have he' : v2 h.P.v 0 0 = 0 := by
          simpa [Initial.angular,Initial.swap,Parts.swap] using hq
        exact h.P.vertical_ne (he.symm ▸ hp) he'

private theorem resolve_cases (m n : ℕ) : Cases m n := by
  induction m using Nat.strong_induction_on generalizing n with
  | h m hm =>
    induction n using Nat.strong_induction_on with
    | h n hn =>
      have hi : InvariantCase m n := @resolve_invariant m n hm hn
      exact ⟨hi, resolve_transverse m n hm hi⟩

/-- Every isolated polynomial singularity with finite complex zero set
has a terminating local reduction by real point blow-ups. -/
theorem resolved {p q : Poly} (hf : (zeros p q).Finite) : Resolved p q := by
  by_cases hp : restriction p = 0
  · have hq : restriction q ≠ 0 := by
      intro he
      have hi : (Set.univ : Set ℂ).Finite := by
        refine (hf.image Prod.snd).subset ?_
        intro x _
        exact ⟨(0,x), ⟨restriction_zero.mp hp x,restriction_zero.mp he x⟩,rfl⟩
      exact Set.infinite_univ hi
    obtain ⟨f,he⟩ := divide_axis (restriction_zero.mp hp)
    exact from_cases (resolve_cases (restriction q).natDegree) hf
      (.inl ⟨f,he,.inr (Small.of_degree hq (by omega))⟩)
  · exact from_cases (resolve_cases (restriction p).natDegree) hf
      (.inr (Small.of_degree hp le_rfl))

end
end Dulac.Resolution
