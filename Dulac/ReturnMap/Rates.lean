module

public import Dulac.ReturnMap.Height
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # Height shifts from leading power and exponential rates (§6.4) -/

namespace Dulac.ReturnMap

open Filter Function Asymptotics
open scoped Topology

variable {f : ℝ → ℝ} {a ρ : ℝ}

theorem level_one (x : ℝ) : level 1 x = -Real.log x := Real.log_inv x

/-- Includes a saddle passage with arbitrary positive characteristic ratio. -/
theorem shift_power (hf : Tendsto f right right) (ha : 0 < a) (hρ : 0 < ρ)
    (hl : Tendsto (fun x => f x / x ^ ρ) right (𝓝 a)) : Shift f 0 0 := by
  apply shift_of_ratio hρ hf
  have h0 := (hl.log ha.ne').div_atTop (level_tends 1)
  have h : Tendsto (fun x => ρ - Real.log (f x / x ^ ρ) / level 1 x) right (𝓝 ρ) := by
    simpa only [sub_zero] using h0.const_sub ρ
  refine h.congr' ?_
  have hp : ∀ᶠ x in right, 0 < x := self_mem_nhdsWithin
  filter_upwards [hp, hf.eventually hp, (level_tends 1).eventually_ne_atTop 0] with x hx hy hL
  change ρ - Real.log (f x / x ^ ρ) / level 1 x = level 1 (f x) / level 1 x
  rw [Real.log_div hy.ne' (Real.rpow_pos_of_pos hx _).ne', Real.log_rpow hx]
  field_simp
  simp only [level_one]
  ring

/-- For a contracting passage, −log(f x) has positive leading term a/x^ρ. -/
theorem shift_exponential (hf : Tendsto f right right) (ha : 0 < a) (hρ : 0 < ρ)
    (hl : Tendsto (fun x => level 1 (f x) * x ^ ρ) right (𝓝 a)) : Shift f 1 0 := by
  apply shift_of_ratio hρ hf
  have h0 := (hl.log ha.ne').div_atTop (level_tends 1)
  have h : Tendsto (fun x => ρ + Real.log (level 1 (f x) * x ^ ρ) / level 1 x) right (𝓝 ρ) := by
    simpa only [add_zero] using h0.const_add ρ
  refine h.congr' ?_
  have hp : ∀ᶠ x in right, 0 < x := self_mem_nhdsWithin
  have hL := (level_tends 1).eventually_ne_atTop 0
  filter_upwards [hp, hf.eventually hL, hL] with x hx hy hL
  change ρ + Real.log (level 1 (f x) * x ^ ρ) / level 1 x =
    Real.log (level 1 (f x)) / level 1 x
  rw [Real.log_mul hy (Real.rpow_pos_of_pos hx _).ne', Real.log_rpow hx]
  field_simp
  simp only [level_one]
  ring

end Dulac.ReturnMap
