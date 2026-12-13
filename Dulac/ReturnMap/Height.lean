module

public import Dulac.ReturnMap.Endpoint
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Comparing iterated logarithms for words of nonzero height

One can handle arbitrary prefix heights directly for this part of
Theorem 6.31. At high enough logarithmic levels, a contraction shifts
the level by one and its inverse shifts it back. The composition law
is additive. No information about flat *balanced* displacements follows
from this comparison.
-/

namespace Dulac.ReturnMap

open Function Filter Asymptotics
open scoped Topology

noncomputable section

/-- Level one is log(1/x). All levels tend to positive infinity. -/
def level : ℕ → ℝ → ℝ
  | 0, x => x⁻¹
  | n + 1, x => Real.log (level n x)

theorem level_tends (n : ℕ) : Tendsto (level n) right atTop := by
  induction n with
  | zero => exact tendsto_inv_nhdsGT_zero
  | succ k ih => exact Real.tendsto_log_atTop.comp ih

theorem level_gap {i j : ℕ} (h : i < j) : level j =o[right] level i := by
  have ha (n : ℕ) : level (n+1) =o[right] level n :=
    Real.isLittleO_log_id_atTop.comp_tendsto (level_tends n)
  induction j, h using Nat.le_induction with
  | base => exact ha i
  | succ k hk ih => exact (ha k).trans ih

variable {f g : ℝ → ℝ}

theorem level_order (n : ℕ) (hf : Tendsto f right right) (hg : Tendsto g right right) :
    ∀ᶠ x in right, (level n (f x) < level n (g x) ↔ g x < f x) := by
  induction n with
  | zero =>
    have hp : ∀ᶠ x in right, 0 < x := self_mem_nhdsWithin
    filter_upwards [hf.eventually hp, hg.eventually hp] with x hx hy
    exact inv_lt_inv₀ hx hy
  | succ n ih =>
    have hp := (level_tends n).eventually_gt_atTop 0
    filter_upwards [hf.eventually hp, hg.eventually hp, ih] with x hx hy hi
    exact (Real.log_lt_log_iff hx hy).trans hi

/-- Positive height c−e means the output has c−e additional log levels. -/
def Shift (f : ℝ → ℝ) (c e : ℕ) : Prop :=
  ∀ k : ℕ, (level (k+2+c) ∘ f) ~[right] level (k+2+e)

variable {c e d b : ℕ}

theorem Shift.id : Shift id 0 0 := fun _ => IsEquivalent.refl

theorem Shift.comp (h : Shift f c e) (i : Shift g d b) (hg : Tendsto g right right) :
    Shift (f ∘ g) (c+d) (e+b) := by
  intro k
  have hf := (h (k+d)).comp_tendsto hg
  have hi := i (k+e)
  rw [show k+d+2+c = k+2+(c+d) by omega, show k+d+2+e = k+e+2+d by omega] at hf
  rw [show k+e+2+b = k+2+(e+b) by omega] at hi
  exact hf.trans hi

theorem Shift.inverse (h : Shift f c e) (hg : Tendsto g right right)
    (he : ∀ᶠ x in right, f (g x) = x) : Shift g e c := by
  intro k
  have he' : ((level (k+2+c) ∘ f) ∘ g) =ᶠ[right] level (k+2+c) :=
    he.mono fun _ hx => congrArg _ hx
  exact ((h k).comp_tendsto hg).symm.trans_eventuallyEq he'

/-- A positive finite limiting ratio becomes equivalence after taking logarithms. -/
theorem log_equivalent {a : ℝ} (ha : 0 < a) (hf : Tendsto f right atTop)
    (hg : Tendsto g right atTop) (hr : Tendsto (fun x => f x / g x) right (𝓝 a)) :
    (Real.log ∘ f) ~[right] (Real.log ∘ g) := by
  have hlog := Real.tendsto_log_atTop.comp hg
  apply (isEquivalent_iff_tendsto_one (hlog.eventually_ne_atTop 0)).mpr
  have h0 := (hr.log ha.ne').div_atTop hlog
  have h1 : Tendsto (fun x => Real.log (f x / g x) / Real.log (g x) + 1) right (𝓝 1) := by
    simpa using h0.add_const 1
  refine h1.congr' ?_
  filter_upwards [hf.eventually_ne_atTop 0, hg.eventually_ne_atTop 0,
    hlog.eventually_ne_atTop 0] with x hx hy hz
  change Real.log (g x) ≠ 0 at hz
  change Real.log (f x / g x) / Real.log (g x) + 1 = Real.log (f x) / Real.log (g x)
  rw [Real.log_div hx hy, sub_div, div_self hz, sub_add_cancel]

theorem shift_of_ratio {a : ℝ} (ha : 0 < a) (hf : Tendsto f right right)
    (hr : Tendsto (fun x => level (1+c) (f x) / level (1+e) x) right (𝓝 a)) :
    Shift f c e := by
  intro k
  induction k with
  | zero =>
    rw [show 0+2+c = (1+c)+1 by omega, show 0+2+e = (1+e)+1 by omega]
    exact log_equivalent ha ((level_tends (1+c)).comp hf) (level_tends (1+e)) hr
  | succ k ih =>
    rw [show k+1+2+c = (k+2+c)+1 by omega, show k+1+2+e = (k+2+e)+1 by omega]
    exact ih.log (level_tends _)

private theorem lt_of_gap (h : f =o[right] g) (hg : Tendsto g right atTop) :
    ∀ᶠ x in right, f x < g x := by
  filter_upwards [h.bound (by norm_num : 0 < (1/2 : ℝ)), hg.eventually_gt_atTop 0] with x hx hy
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hy] at hx
  linarith [le_abs_self (f x)]

theorem Shift.below (h : Shift f c e) (hf : Tendsto f right right) (he : e < c) :
    ∀ᶠ x in right, f x < x := by
  have hg : level (2+c) =o[right] (level (2+c) ∘ f) :=
    (level_gap (show 2+e < 2+c by omega)).trans_isBigO (h 0).isBigO_symm
  filter_upwards [lt_of_gap hg ((level_tends _).comp hf),
    level_order (2+c) tendsto_id hf] with x hx heq
  exact heq.mp hx

theorem Shift.above (h : Shift f c e) (hf : Tendsto f right right) (hc : c < e) :
    ∀ᶠ x in right, x < f x := by
  have hg : (level (2+c) ∘ f) =o[right] level (2+c) :=
    (h 0).trans_isLittleO (level_gap (show 2+c < 2+e by omega))
  filter_upwards [lt_of_gap hg (level_tends _), level_order (2+c) hf tendsto_id] with x hx heq
  exact heq.mp hx

end
end Dulac.ReturnMap
