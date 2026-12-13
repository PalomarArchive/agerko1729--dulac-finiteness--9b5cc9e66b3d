module

public import Dulac.Geometry.Lift
public import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section

/-!
# The projective one-form of §7.1

We lift Q, −P and yP−xQ to the least simultaneous degree. If every
coefficient vanished identically at infinity, we could divide *all* three by Z
and lower that degree. Thus this construction also covers radial leading parts.
-/

namespace Dulac.Geometry

open MvPolynomial

noncomputable section

theorem v3_difference (F : Poly3) : ∃ G : Poly3, ∀ x y z : ℂ,
    v3 F x y z = v3 F x y 0 + z * v3 G x y z := by
  induction F using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp [v3]⟩
  | add p q hp hq =>
    obtain ⟨F, hF⟩ := hp
    obtain ⟨G, hG⟩ := hq
    refine ⟨F + G, ?_⟩
    intro x y z
    simp only [v3, eval₂_add]
    unfold v3 at hF hG
    rw [hF x y z, hG x y z]
    ring
  | mul_X p i hp =>
    obtain ⟨F, hF⟩ := hp
    fin_cases i
    · refine ⟨F * X 0, ?_⟩
      intro x y z
      simp [v3]
      unfold v3 at hF
      rw [hF x y z]
      ring
    · refine ⟨F * X 1, ?_⟩
      intro x y z
      simp [v3]
      unfold v3 at hF
      rw [hF x y z]
      ring
    · exact ⟨p, by simp [v3, mul_comm]⟩

variable {P Q : Poly} {n : ℕ} {F : Poly3}

theorem Lifts.lower (h : Lifts P (n+1) F) (hF : ∀ x y, v3 F x y 0 = 0) :
    ∃ G, Lifts P n G := by
  obtain ⟨G, hG⟩ := v3_difference F
  refine ⟨G, ?_⟩
  intro x y t ht
  apply mul_left_cancel₀ ht
  have he := h x y t ht
  rw [hG, hF, zero_add, pow_succ', mul_assoc] at he
  exact he

theorem Lifts.zero_of_degree_zero (h : Lifts P 0 F) (hF : v3 F 0 0 0 = 0) : P = 0 := by
  apply v2_ext_zero
  intro x y
  simpa [hF] using (h.along x y 0).symm

def angular (P Q : Poly) : Poly := X 1 * P - X 0 * Q

@[simp] theorem v2_angular (P Q : Poly) (x y : ℂ) :
    v2 (angular P Q) x y = y * v2 P x y - x * v2 Q x y := by
  simp [angular, v2, eval₂_sub]

@[simp] theorem v2_neg (P : Poly) (x y : ℂ) : v2 (-P) x y = -v2 P x y := by
  simp [v2, eval₂_neg]

/-- A homogeneous form without the equator as a component of its zero set. -/
structure Form (P Q : Poly) where
  degree : ℕ
  a : Poly3
  b : Poly3
  c : Poly3
  ha : Lifts Q degree a
  hb : Lifts (-P) degree b
  hc : Lifts (angular P Q) degree c
  atInfinity : ∃ x y, v3 a x y 0 ≠ 0 ∨ v3 b x y 0 ≠ 0 ∨ v3 c x y 0 ≠ 0

theorem form_exists (hne : P ≠ 0 ∨ Q ≠ 0) : Nonempty (Form P Q) := by
  classical
  let S : ℕ → Prop := fun n => (∃ a, Lifts Q n a) ∧ (∃ b, Lifts (-P) n b) ∧
    (∃ c, Lifts (angular P Q) n c)
  have h : ∃ n, S n := by
    obtain ⟨i, a, ha⟩ := exists_lift Q
    obtain ⟨j, b, hb⟩ := exists_lift (-P)
    obtain ⟨k, c, hc⟩ := exists_lift (angular P Q)
    exact ⟨i+j+k, ha.extend (by omega), hb.extend (by omega), hc.extend (by omega)⟩
  have hm : ∀ k, S k → Nat.find h ≤ k := fun _ hk => Nat.find_min' h hk
  have hw := Nat.find_spec h
  generalize Nat.find h = n at hm hw
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := hw
  refine ⟨⟨n, a, b, c, ha, hb, hc, ?_⟩⟩
  by_contra! he
  cases n with
  | zero =>
    have hq := ha.zero_of_degree_zero (he 0 0).1
    have hp := hb.zero_of_degree_zero (he 0 0).2.1
    exact hne.elim (fun hn => hn (neg_eq_zero.mp hp)) (fun hn => hn hq)
  | succ k =>
    have hk : S k := ⟨ha.lower (fun x y => (he x y).1),
      hb.lower (fun x y => (he x y).2.1), hc.lower (fun x y => (he x y).2.2)⟩
    exact Nat.not_succ_le_self k (hm k hk)

/-- The form annihilates the Euler field, including on the equator. -/
theorem Form.euler (w : Form P Q) (x y z : ℂ) :
    x * v3 w.a x y z + y * v3 w.b x y z + z * v3 w.c x y z = 0 := by
  have hc (F : Poly3) : Continuous (v3 F x y) :=
    continuous_v3 F continuous_const continuous_const continuous_id
  refine eq_of_off_zero (f := fun u => x * v3 w.a x y u + y * v3 w.b x y u +
    u * v3 w.c x y u) (g := fun _ => 0)
    (((continuous_const.mul (hc _)).add (continuous_const.mul (hc _))).add
      (continuous_id.mul (hc _))) continuous_const ?_ z
  intro u hu
  rw [w.ha.chart _ _ _ hu, w.hb.chart _ _ _ hu, w.hc.chart _ _ _ hu,
    v2_neg, v2_angular]
  field_simp
  ring

end
end Dulac.Geometry
