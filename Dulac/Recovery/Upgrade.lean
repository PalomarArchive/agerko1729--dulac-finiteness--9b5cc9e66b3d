module

public import Dulac.Recovery.Slab
public import Dulac.Recovery.Growth

@[expose] public section

/-!
# Improving the order of decay

The functions on successive bands can change, but only by superexponentially
small errors. Multiply by a suitable holomorphic exponential and apply
`Slab.propagate`. This is used with a logarithmic level on winding cores
and with a linear level on angular strips.
-/

noncomputable section

open Set Filter

namespace Dulac.Recovery.Slab

variable (S : Slab) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (F : ℂ → ℂ) (f : ℝ → ℂ → E) (N err : ℝ → ℝ) (b : ℝ)

/-- Bounds on a single band. `F` determines the holomorphic multiplier. -/
structure Control (x : ℝ) : Prop where
  holo : ∀ z ∈ S.band x, DifferentiableAt ℂ F z
  diff : ∀ z ∈ S.band x, DifferentiableAt ℂ (f x) z
  growth : ∀ z ∈ S.band x, (F z).re ≤ Real.exp (b*(x+1))
  bound : ∀ z ∈ S.band x, ‖f x z‖ ≤ 1
  center : ∀ z ∈ S.dom, S.level z = x → (F z).re ≤ N x
  side : ∀ z ∈ S.band x, z ∉ S.dom → (F z).re ≤ 0
  far : ∃ R, ∀ z ∈ S.band x, R ≤ ‖z‖ → ‖f x z‖ ≤ err x
  seam : ∀ z ∈ S.dom, S.level z ∈ Icc x (x+1) → ‖f (x+1) z - f x z‖ ≤ err x

/-- Arbitrarily fast decay in the scale `Re F`. -/
def Flat : Prop := ∀ B > (0:ℝ), ∀ᶠ x : ℝ in atTop,
  ∀ z ∈ S.dom, S.level z = x → ‖f x z‖ ≤ Real.exp (-B*(F z).re)

variable {F f N err b}

lemma center_mem {z : ℂ} {x : ℝ} (hz : z ∈ S.dom) (hx : S.level z = x) : z ∈ S.band x :=
  ⟨subset_closure hz,by simp [hx]⟩

theorem weighted_bound {X K : ℝ} (hk : 0 < K) (hn : 0 ≤ N X)
    (hc : ∀ x ≥ X, S.Control F f N err b x)
    (hbudget : ∀ n : ℕ,
      Real.exp (K * Real.exp (b*(X+n+1))) * err (X+n) ≤ (1/2:ℝ)^n / 8)
    (hflat : S.Flat F f) {z : ℂ} (hz : z ∈ S.dom) (n : ℕ) (hx : S.level z = X+n) :
    ‖f (X+n) z‖ ≤ 2 * Real.exp (-K*((F z).re - N X)) := by
  let u := fun z ↦ Complex.exp ((K:ℂ)*(F z - (N X : ℂ)))
  let g := fun (n : ℕ) z ↦ u z • f (X+n) z
  have hnorm (z : ℂ) : ‖u z‖ = Real.exp (K*((F z).re - N X)) := by
    simp [u,Complex.norm_exp,Complex.mul_re]
  have hh (n : ℕ) := hc (X+n) (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hu (n : ℕ) (z : ℂ) (hz : z ∈ S.band (X+n)) :
      ‖u z‖ ≤ Real.exp (K * Real.exp (b*(X+n+1))) := by
    rw [hnorm,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left ((sub_le_self _ hn).trans ((hh n).growth z hz)) hk.le
  have hunit (n : ℕ) (z : ℂ) (hz : z ∈ S.band (X+n)) (h : (F z).re ≤ N X) :
      ‖g n z‖ ≤ 1 := by
    rw [show g n z = u z • f (X+n) z from rfl,norm_smul,hnorm]
    exact (mul_le_of_le_one_right (Real.exp_nonneg _) ((hh n).bound z hz)).trans
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.mpr h)))
  have H : ‖g n z‖ ≤ 2 := by
    refine S.propagate X g ?_ ?_ ?_ ?_ ?_ ?_ ?_ n z hz hx
    · intro n z hz
      have h := (hh n).holo z hz
      have hj := (hh n).diff z hz
      unfold g u
      fun_prop
    · exact fun n z hz h' ↦ hunit n z hz (((hh n).side z hz h').trans hn)
    · intro n
      obtain ⟨R,hR⟩ := (hh n).far
      refine ⟨R,fun z hz hR' ↦ ?_⟩
      rw [show g n z = u z • f (X+n) z from rfl,norm_smul]
      have hj := (mul_le_mul (hu n z hz) (hR z hz hR') (norm_nonneg _) (Real.exp_nonneg _)).trans
        (hbudget n)
      linarith [show (1/2:ℝ)^n ≤ 1 from pow_le_one₀ (by norm_num) (by norm_num)]
    · intro n
      refine ⟨Real.exp (K * Real.exp (b*(X+n+1))),fun z hz he ↦ ?_⟩
      have ht := S.center_mem hz he
      rw [show g n z = u z • f (X+n) z from rfl,norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ((hh n).bound z ht)).trans (hu n z ht)
    · intro z hz he
      exact hunit 0 z (by simpa using S.center_mem hz he) ((hc X le_rfl).center z hz he)
    · obtain ⟨M,hM⟩ := eventual_nat (hflat K hk) X
      refine ⟨M,fun n hn' z hz he ↦ ?_⟩
      rw [show g n z = u z • f (X+n) z from rfl,norm_smul,hnorm]
      refine (mul_le_mul_of_nonneg_left (hM n hn' z hz he) (Real.exp_nonneg _)).trans ?_
      rw [← Real.exp_add,Real.exp_le_one_iff]
      linarith [mul_nonneg hk.le hn]
    · intro n z hz ht
      have ht' : z ∈ S.band (X+n) := ⟨subset_closure hz,by linarith [ht.1],ht.2⟩
      simp only [g,Nat.cast_add,Nat.cast_one,← add_assoc,← smul_sub,norm_smul]
      exact (mul_le_mul (hu n z ht') ((hh n).seam z hz ht)
        (norm_nonneg _) (Real.exp_nonneg _)).trans (hbudget n)
  rw [show g n z = u z • f (X+n) z from rfl,norm_smul,hnorm,mul_comm] at H
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  exact H

/-- Improve decay from the flatness scale to any exponent below the error scale
allowed by the growth and gain estimates. -/
theorem upgrade {q a c r : ℝ} (hq : 0 < q) (ha : 0 ≤ a) (hr : 0 < r)
    (hcost : a+b < q) (hgain : r < a+c)
    (hn : ∀ᶠ x : ℝ in atTop, 0 ≤ N x)
    (hc : ∀ᶠ x : ℝ in atTop, S.Control F f N (small q) b x)
    (hflat : S.Flat F f) (m : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ z ∈ S.dom, S.level z = x →
      Real.exp (c*(x-m)) ≤ (F z).re - N (x-m) → ‖f x z‖ ≤ small r x := by
  have h : ∀ᶠ X : ℝ in atTop, ∀ z ∈ S.dom, S.level z = X+m →
      Real.exp (c*X) ≤ (F z).re - N X → ‖f (X+m) z‖ ≤ small r (X+m) := by
    filter_upwards [hn,eventual_uniform hc,seam_budget hq ha hcost,
      small_compare hr hgain m] with X hn' hc' hb' hs' z hz hl hF
    refine (S.weighted_bound (Real.exp_pos (a*X)) hn' hc' hb' hflat hz m hl).trans ?_
    refine le_trans ?_ hs'
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [small,Real.exp_le_exp,add_mul,Real.exp_add,neg_mul,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left hF (Real.exp_nonneg _)
  simpa only [← sub_eq_add_neg,sub_add_cancel] using eventual_shift h (-(m:ℝ))

end Dulac.Recovery.Slab
