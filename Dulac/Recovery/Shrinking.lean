module

public import Dulac.Recovery.Winding

@[expose] public section

/-!
# Shrinking cores and summand domains

The lifted argument has absolute value `|T.im|`. The radial part of the
sector condition is automatic on the baseline core.
-/

noncomputable section

open Set
open scoped NNReal

namespace Dulac.Recovery

/-- Domain and weight parameters of Definition 3.7. -/
structure Weights where
  base : Core
  orders : Finset ℝ≥0
  nonempty : orders.Nonempty
  angle : ℝ
  wide : Real.pi / 2 < angle
  rate : ℝ
  grows : 1 < rate

namespace Weights

variable (w : Weights)

def order : ℝ≥0 := w.orders.max' w.nonempty

def shrink (n : ℕ) (ω : ℝ≥0) : Core where
  L := w.base.L + ω * Real.log (n+1)
  κ := w.base.κ
  pos := w.base.pos
  lt := w.base.lt.trans_le (le_add_of_nonneg_right (mul_nonneg ω.prop
    (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg n)))))

@[simp] lemma shrink_zero (n : ℕ) : w.shrink n 0 = w.base := by simp [shrink]

/-- The core of the nth summand, governed by the largest order. -/
def core (n : ℕ) : Core := w.shrink n w.order

/-- The domain of the nth summand, (3.16). -/
def dom (n : ℕ) : Set ℂ :=
  {T | T ∈ w.base.domain ∧ ∀ ω ∈ w.orders,
    |T.im| < w.angle * ω ∨ T ∈ (w.shrink n ω).domain}

/-- Common domain of the series. -/
def common : Set ℂ :=
  {T | T ∈ w.base.domain ∧ ∀ ω ∈ w.orders, ω ≠ 0 → |T.im| < w.angle * ω}

lemma shrink_subset {n m : ℕ} (hn : n ≤ m) {a b : ℝ≥0} (ha : a ≤ b) :
    (w.shrink m b).domain ⊆ (w.shrink n a).domain := by
  refine (w.shrink n a).nested (d' := w.shrink m b) ?_ le_rfl
  change w.base.L + _ ≤ w.base.L + _
  have hj : (n : ℝ) ≤ m := Nat.cast_le.mpr hn
  have hl := Real.log_le_log (show 0 < (n:ℝ)+1 by positivity) (add_le_add_left hj 1)
  have hpos := Real.log_nonneg (show 1 ≤ (n:ℝ)+1 from le_add_of_nonneg_left (Nat.cast_nonneg _))
  exact add_le_add_right (mul_le_mul (show (a:ℝ) ≤ b from ha) hl hpos b.prop) _

theorem core_subset_dom (n : ℕ) : (w.core n).domain ⊆ w.dom n := by
  intro T hT
  have h := w.shrink_subset (n := n) le_rfl (show 0 ≤ w.order from zero_le) hT
  rw [shrink_zero] at h
  exact ⟨h,fun ω hω ↦ Or.inr (w.shrink_subset le_rfl (Finset.le_max' _ _ hω) hT)⟩

theorem dom_antitone : Antitone w.dom := by
  intro n m h T hT
  exact ⟨hT.1,fun a ha ↦ (hT.2 a ha).imp_right (fun h' ↦ w.shrink_subset h le_rfl h')⟩

lemma common_subset (n : ℕ) : w.common ⊆ w.dom n := by
  intro T hT
  refine ⟨hT.1,fun ω hω ↦ ?_⟩
  by_cases h : ω = 0
  · right; simpa [h] using hT.1
  · exact Or.inl (hT.2 ω hω h)

theorem common_eq : w.common = ⋂ n, w.dom n := by
  refine Subset.antisymm (subset_iInter w.common_subset) ?_
  intro T hT
  rw [mem_iInter] at hT
  refine ⟨(hT 0).1,fun a ha hn ↦ ?_⟩
  have hp : 0 < (a:ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hn)
  obtain ⟨n,h⟩ := exists_nat_gt (Real.exp ((T.re - w.base.L)/a))
  refine ((hT n).2 a ha).resolve_right fun hx ↦ ?_
  have he := Real.log_lt_log (Real.exp_pos _) (h.trans (lt_add_one _))
  rw [Real.log_exp, div_lt_iff₀ hp] at he
  have hlt : w.base.L + a*Real.log (n+1) < T.re := hx.1
  linarith

lemma real_mem_common {x : ℝ} (hx : w.base.L < x) : (x:ℂ) ∈ w.common := by
  refine ⟨w.base.real_mem hx,fun ω _ hn ↦ ?_⟩
  have hw : 0 < w.angle := (half_pos Real.pi_pos).trans w.wide
  simpa using mul_pos hw (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hn))

/-- Exponential weights dominate the cost of any fixed cutoff. -/
theorem exp_cost {b : ℝ} (hb : 0 ≤ b) :
    ∃ K > (0:ℝ), ∀ n, Real.exp (b*(w.core n).L) ≤ K * w.rate ^ n := by
  have hr := Real.log_pos w.grows
  let A := b * (w.order:ℝ)
  have hA : 0 ≤ A := mul_nonneg hb w.order.prop
  let c := Real.log w.rate / (A+1)
  have hc : 0 < c := div_pos hr (by positivity)
  have hmul : A*c ≤ Real.log w.rate := by
    have h := div_mul_cancel₀ (Real.log w.rate) (show (A+1) ≠ 0 by positivity)
    change c*(A+1) = _ at h
    linarith
  let B := b*w.base.L + A*(c-1-Real.log c)
  refine ⟨Real.exp B, Real.exp_pos _,fun n ↦ ?_⟩
  have hj := Real.log_le_sub_one_of_pos (mul_pos hc (show 0 < (n:ℝ)+1 by positivity))
  rw [Real.log_mul hc.ne' (by positivity)] at hj
  have hk := mul_le_mul_of_nonneg_left hj hA
  have he := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (α := ℝ) n)
  rw [← Real.exp_log (zero_lt_one.trans w.grows), ← Real.exp_nat_mul, ← Real.exp_add,
    Real.exp_le_exp]
  change b*(w.base.L + (w.order:ℝ)*Real.log (n+1)) ≤ _
  rw [mul_add,← mul_assoc]
  change b * w.base.L + A * _ ≤ _
  dsimp only [B]
  linarith

lemma isOpen_dom (n : ℕ) : IsOpen (w.dom n) := by
  rw [show w.dom n = w.base.domain ∩ ⋂ a ∈ w.orders,
    ({T : ℂ | |T.im| < w.angle * a} ∪ (w.shrink n a).domain) by ext; simp [dom]]
  apply w.base.isOpen_domain.inter
  exact isOpen_biInter_finset fun a _ ↦ (isOpen_lt Complex.continuous_im.abs continuous_const).union
    (w.shrink n a).isOpen_domain

lemma isOpen_common : IsOpen w.common := by
  rw [show w.common = w.base.domain ∩ ⋂ a ∈ w.orders.erase 0,
    {T : ℂ | |T.im| < w.angle * a} by ext; simp [common, and_comm]]
  exact w.base.isOpen_domain.inter (isOpen_biInter_finset fun _ _ ↦
    isOpen_lt Complex.continuous_im.abs continuous_const)

end Weights
end Dulac.Recovery
