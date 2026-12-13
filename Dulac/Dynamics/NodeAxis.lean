module

public import Dulac.Dynamics.ChangeWords
public import Dulac.Saddle.Tails
public import Dulac.SaddleNode.Passage

@[expose] public section

/-!
# Signs along saddle-node trajectories

Along a solution the first coordinate satisfies a linear equation
with continuous coefficient. Its values on a connected time
interval are all positive multiples of one another.
-/

namespace Dulac.SaddleNode

open Set Function Filter Surface
open scoped Topology

variable {X : Plane → Plane} {w B : Plane → ℝ} {k : ℕ} {P : Polynomial ℝ}

def Models (X : Plane → Plane) (w : Plane → ℝ) (k : ℕ) (P : Polynomial ℝ) (B : Plane → ℝ)
    (p : Plane) : Prop := ContinuousAt w p ∧ X p = w p • preparedField k P B p

theorem Models.neg {p : Plane} (h : Models X w k P B p) : Models (-X) (-w) k P B p :=
  ⟨h.1.neg,by simp [h.2]⟩

theorem Models.first {p : Plane} (h : Models X w k P B p) :
    (X p).1 = (w p * p.1^k) * p.1 := by simp [h.2,preparedField,pow_succ,mul_assoc]

theorem Models.axis {p : Plane} (h : Models X w k P B p) (he : p.1 = 0) :
    X p = (0,(w p * P.eval 0) * p.2) := by simp [h.2,preparedField,he,mul_assoc]

theorem constant_segment {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f 0 t) : f b = f a := by
  rcases hab.eq_or_lt with rfl | hab'
  · rfl
  exact constant_of_derivWithin_zero (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hab' t (Ico_subset_Icc_self ht))) b (right_mem_Icc.mpr hab)

private theorem scalar_segment {a b : ℝ} {x v : ℝ → ℝ} (hab : a ≤ b)
    (hv : ContinuousOn v (Icc a b)) (hd : ∀ t ∈ Icc a b, HasDerivAt x (v t * x t) t) :
    ∃ u > 0, x b = u * x a := by
  let g := fun t => v (max a (min b t))
  have hg : Continuous g := hv.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
    (fun _ => ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩)
  let z := fun t => ∫ s in a..t, g s
  have hz (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt z (v t) t := by
    have h := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable a t)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
    rw [show g t = v t by simp [g,ht.1,ht.2]] at h
    exact h
  have h : Real.exp (-z b) * x b = Real.exp (-z a) * x a :=
    constant_segment (f := fun t => Real.exp (-z t) * x t) hab fun t ht =>
      (((hz t ht).neg.exp).mul (hd t ht)).congr_deriv (by ring)
  exact ⟨Real.exp (-z a) / Real.exp (-z b),by positivity,by
    rw [div_mul_eq_mul_div,eq_div_iff (Real.exp_ne_zero _),mul_comm]
    exact h⟩

theorem first_segment {a b : ℝ} {γ : ℝ → Plane} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt γ (X (γ t)) t ∧ Models X w k P B (γ t)) :
    ∃ u > 0, (γ b).1 = u * (γ a).1 := by
  refine scalar_segment (x := fun t => (γ t).1) (v := fun t => w (γ t) * (γ t).1^k) hab ?_ ?_
  · intro t ht
    obtain ⟨hd,hw,_⟩ := hd t ht
    exact ((hw.comp hd.continuousAt).mul (hd.continuousAt.fst.pow k)).continuousWithinAt
  · intro t ht
    rw [← (hd t ht).2.first]
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hd t ht).1

theorem first_runs {W : Set Plane} {x y : Plane} (hW : ∀ p ∈ W, Models X w k P B p)
    (hr : Runs X W x y) : ∃ u > 0, y.1 = u * x.1 := by
  obtain ⟨T,γ,hT,h₀,h₁,h⟩ := hr
  rw [← h₀,← h₁]
  exact first_segment hT.le (fun t ht => ⟨(h t ht).1,hW _ (h t ht).2⟩)

end Dulac.SaddleNode
