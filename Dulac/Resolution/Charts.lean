module

public import Dulac.Resolution.Profiles

@[expose] public section

/-! # The strict transform in both charts, including the radial case -/

namespace Dulac.Resolution

open MvPolynomial Set
open Dulac.Geometry (v2 eq_of_off_zero)

noncomputable section

variable {p q r s : Poly} {n k : ℕ}

theorem restriction_zero : restriction p = 0 ↔ ∀ y, v2 p 0 y = 0 := by
  constructor
  · intro h y; rw [← eval_restriction, h, Polynomial.eval_zero]
  · intro h; exact Polynomial.funext (by simp [h])

theorem Transform.translate (h : Transform p q 0 k r s) (a : ℝ) :
    Transform p q a k (shift r a) (shift s a) := by
  constructor
  · apply v2_ext
    intro x y
    simpa using (h.complex_eq x (y+a)).1
  · apply v2_ext
    intro x y
    simpa using (h.complex_eq x (y+a)).2
  · obtain ⟨t, ht⟩ := h.primitive
    exact ⟨t - a, by simpa using ht⟩

theorem Parts.horizontal_zero (P : Parts p n) (hp : restriction p = 0) :
    v2 P.v 0 0 = 0 := by
  have h := P.vertical_axis
  rw [hp, eq_comm, mul_eq_zero] at h
  have hm := h.resolve_left (pow_ne_zero _ Polynomial.X_ne_zero)
  simpa using (restriction_zero.mp hm 0)

theorem Parts.lower_degree (P : Parts p n) (hp : restriction p = 0)
    (hP : restriction P.u ≠ 0) : (restriction P.u).natDegree < n :=
  lt_of_le_of_ne P.degree.1 (fun he => P.degree.2 hP he (P.horizontal_zero hp))

namespace Initial

variable (h : Initial p q)

def swap : Initial (flip q) (flip p) where
  n := h.n
  pos := h.pos
  P := h.Q.swap
  Q := h.P.swap
  active := by
    by_contra! he
    obtain ⟨t, ht | ht⟩ := h.active
    · exact ht (h.P.swap.flip_zero (fun y => (he y).2) t)
    · exact ht (h.Q.swap.flip_zero (fun y => (he y).1) t)

def angular := h.Q.u - X 1 * h.P.u

theorem restriction_angular : restriction h.angular =
    restriction h.Q.u - Polynomial.X * restriction h.P.u :=
  Polynomial.funext (by simp [angular])

/-- Dicriticality is independent of the chosen chart. -/
theorem angular_swap_zero (hz : restriction h.angular = 0) : restriction h.swap.angular = 0 := by
  apply restriction_zero.mpr
  intro y
  refine eq_of_off_zero (f := v2 h.swap.angular 0) (g := fun _ => 0)
    (continuous_v2 _ continuous_const continuous_id) continuous_const ?_ y
  intro t ht
  have he := restriction_zero.mp hz t⁻¹
  have hp := h.P.swap.change_chart 0 t ht
  have hq := h.Q.swap.change_chart 0 t ht
  simp only [Parts.swap, zero_mul] at hp hq
  simp only [angular, v2_sub, v2_mul, v2_Y, sub_eq_zero] at he ⊢
  change v2 h.P.v 0 t = t * v2 h.Q.v 0 t
  rw [hp, hq, he]
  field_simp

theorem angular_swap_iff : restriction h.swap.angular = 0 ↔ restriction h.angular = 0 :=
  ⟨fun he => h.swap.angular_swap_zero he, h.angular_swap_zero⟩

def power : ℕ := if restriction h.angular = 0 then h.n else h.n-1

@[simp] theorem power_swap : h.swap.power = h.power := by
  unfold power
  simp only [h.angular_swap_iff]
  rfl

theorem regular_transform (hz : restriction h.angular ≠ 0) :
    Transform p q 0 (h.n-1) (X 0 * h.P.u) h.angular := by
  have hp : (X 0 : Poly)^(h.n-1) * X 0 = X 0 ^ h.n := by
    rw [← pow_succ, Nat.sub_add_cancel h.pos]
  refine ⟨by rw [h.P.hor, ← mul_assoc, hp], ?_, ?_⟩
  · rw [h.Q.hor, ← hp, angular, map_zero, add_zero]
    ring
  · by_contra! he
    exact hz (restriction_zero.mpr (fun y => (he y).2))

theorem radial_properties (hz : restriction h.angular = 0) :
    restriction h.P.u ≠ 0 ∧ (restriction h.P.u).natDegree < h.n := by
  rw [h.restriction_angular, sub_eq_zero] at hz
  have hp : restriction h.P.u ≠ 0 := by
    intro he
    rw [he, mul_zero] at hz
    obtain ⟨x, hx | hx⟩ := h.active
    · exact hx (restriction_zero.mp he x)
    · exact hx (restriction_zero.mp hz x)
  have hd := h.Q.degree.1
  rw [hz, Polynomial.natDegree_mul Polynomial.X_ne_zero hp, Polynomial.natDegree_X] at hd
  exact ⟨hp, by omega⟩

theorem radial_transform (hz : restriction h.angular = 0) :
    ∃ s, Transform p q 0 h.n h.P.u s := by
  obtain ⟨s, hs⟩ := divide_axis (restriction_zero.mp hz)
  refine ⟨s, h.P.hor, ?_, ?_⟩
  · rw [h.Q.hor, ← hs, angular, map_zero, add_zero]
    ring
  · by_contra! he
    exact (h.radial_properties hz).1 (restriction_zero.mpr fun y => (he y).1)

/-- Values of the polynomial lift chosen by the leading angular part. -/
structure Chart where
  r : Poly
  s : Poly
  trans : Transform p q 0 h.power r s
  radial : restriction h.angular = 0 → r = h.P.u
  invariant : restriction h.angular ≠ 0 → r = X 0 * h.P.u ∧ s = h.angular

theorem chart_exists : Nonempty h.Chart := by
  by_cases hz : restriction h.angular = 0
  · obtain ⟨s, hs⟩ := h.radial_transform hz
    exact ⟨⟨h.P.u, s, by simpa [power, hz] using hs, fun _ => rfl, fun hk => (hk hz).elim⟩⟩
  · exact ⟨⟨X 0 * h.P.u, h.angular, by simpa [power, hz] using h.regular_transform hz,
      fun he => (hz he).elim, fun _ => ⟨rfl,rfl⟩⟩⟩

end Initial
end
end Dulac.Resolution
