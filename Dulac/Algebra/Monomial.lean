module

public import Dulac.Algebra.Composition

@[expose] public section

/-!
# Real monomial pullbacks and their logarithmic lifts

Proposition 4.9 on fixed data, together with the positive graph and
direction transport required in Lemma 4.17.
-/

noncomputable section

open Filter Topology
open scoped NNReal

namespace Dulac.Algebra

open Recovery

variable {m n : ℕ} (M : Rows m n)

theorem liftPower_exp (a : Exponent n) (T : CPoint n) :
    liftPower a T = Complex.exp (-linearSum a T) := by
  simp only [liftPower, power, linearSum, ← Finset.sum_neg_distrib,
    Complex.real_smul, neg_mul, Complex.exp_sum]

theorem linearSum_pull (a : Exponent m) (b : Point m) (T : CPoint n) :
    linearSum a (pull M b T) = (mass a b : ℂ) + linearSum (transfer M a) T := by
  apply Complex.ext
  · rw [linearSum_re, Complex.add_re, Complex.ofReal_re, linearSum_re, mass_transfer]
    simp only [mass, re, pull, Complex.add_re, linearSum_re, Complex.ofReal_re, mul_add,
      Finset.sum_add_distrib]
    exact add_comm _ _
  · rw [linearSum_im, Complex.add_im, Complex.ofReal_im, zero_add, linearSum_im, mass_transfer]
    simp only [mass, im, pull, Complex.add_im, linearSum_im, Complex.ofReal_im, add_zero]

theorem liftPower_pull (a : Exponent m) (b : Point m) (T : CPoint n) :
    liftPower a (pull M b T) = Complex.exp (-(mass a b : ℂ)) * liftPower (transfer M a) T := by
  rw [liftPower_exp, linearSum_pull, neg_add, Complex.exp_add, liftPower_exp]

theorem analyticAt_pull (b : Point m) (T : CPoint n) : AnalyticAt ℂ (pull M b) T := by
  apply analyticAt_pi_iff.mpr
  intro i
  simp only [pull, linearSum, Complex.real_smul]
  refine AnalyticAt.add (Finset.analyticAt_fun_sum _ fun j _ => ?_) analyticAt_const
  exact analyticAt_const.mul ((ContinuousLinearMap.proj j : CPoint n →L[ℂ] ℂ).analyticAt T)

/-- The target grid is allowed to be any enlargement of the transported grid. -/
def MapsGrid (G : Grids m) (H : Grids n) :=
  ∀ (a : Index G) j, (transfer M a.val j : ℝ) ∈ (H j).points

def monomialMap (b : Point m) {G : Grids m} {H : Grids n} (hg : MapsGrid M G H) : PowerMap G H where
  map := pull M b
  analytic := analyticAt_pull M b
  expo := fun a => ⟨transfer M a.val, hg a⟩
  scale := fun a => Complex.exp (-(mass a.val b : ℂ))
  action := fun a => liftPower_pull M a.val b

/-- Contractive realization of (4.30) on the entire weighted presentation. -/
def Family.monomial {A : Region m} {G : Grids m} {H : Grids n} {r : ℝ} (p : Family A G r)
    (hm : ∀ i, ∃ j, 0 < M i j) (b : Point m) (hg : MapsGrid M G H) :
    Family (A.target M b) H r :=
  (monomialMap M b hg).onFamily p p.wide
    (A.target_compatible M b hm).summand (A.target_compatible M b hm).productCore

theorem Family.value_monomial {A : Region m} {G : Grids m} {H : Grids n} {r : ℝ} (p : Family A G r)
    (hm : ∀ i, ∃ j, 0 < M i j) (b : Point m) (hg : MapsGrid M G H) :
    (p.monomial M hm b hg).value = p.value ∘ pull M b := rfl

def mapDir (d : Point n) : Point m := fun i => mass (M i) d

def mapInput (c : Point m) (x : Point n) : Point m := fun i => c i * monomial x (M i)

def shift (c : Point m) : Point m := fun i => -Real.log (c i)

theorem monomial_exp {x : Point n} (hx : ∀ i, 0 < x i) (a : Exponent n) :
    monomial x a = Real.exp (mass a (fun i => Real.log (x i))) := by
  rw [monomial, mass, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.rpow_def_of_pos (hx i), mul_comm]

/-- Compatibility of logarithmic lifts (4.30) on positive orthant points. -/
theorem pull_coords {c : Point m} (hc : ∀ i, 0 < c i) (d : Point n) {x : Point n}
    (hx : ∀ i, 0 < x i) :
    pull M (shift c) (Region.coords d x) =
      Region.coords (mapDir M d) (mapInput M c x) := by
  funext i
  apply Complex.ext
  · rw [pull, Complex.add_re, linearSum_re, Complex.ofReal_re]
    change mass (M i) (fun j => -Real.log (x j)) + -Real.log (c i) =
      -Real.log (c i * monomial x (M i))
    rw [Real.log_mul (hc i).ne' (monomial_pos hx _).ne', monomial_exp hx, Real.log_exp]
    simp only [mass, mul_neg, Finset.sum_neg_distrib, neg_add_rev]
  · rw [pull, Complex.add_im, linearSum_im, Complex.ofReal_im, add_zero]
    rfl

theorem mapDir_pos (hm : ∀ i, ∃ j, 0 < M i j) {d : Point n} (hd : ∀ j, 0 < d j) :
    ∀ i, 0 < mapDir M d i := by
  intro i
  obtain ⟨j, hj⟩ := hm i
  exact Finset.sum_pos' (fun k _ => mul_nonneg (M i k).property (hd k).le)
    ⟨j, Finset.mem_univ _, mul_pos (NNReal.coe_pos.mpr hj) (hd j)⟩

theorem angle_mapDir (hm : ∀ i, ∃ j, 0 < M i j) {d : Point n} (hd : ∀ j, 0 < d j)
    (k : Exponent m) : Region.angle k (mapDir M d) = Region.angle (transfer M k) d := by
  simp only [Region.angle, abs_of_pos (mapDir_pos M hm hd _), abs_of_pos (hd _)]
  exact (mass_transfer M k d).symm

theorem tendsto_mapDir (hm : ∀ i, ∃ j, 0 < M i j) :
    Tendsto (mapDir M) (orthant n) (orthant m) := by
  refine tendsto_orthant_iff.mpr ⟨(eventually_pos _).mono fun _ hx => mapDir_pos M hm hx, ?_⟩
  apply tendsto_pi_nhds.mpr
  intro i
  have h j := (tendsto_coord j).const_mul (M i j : ℝ)
  simpa [mapDir, mass] using tendsto_finsetSum Finset.univ fun j _ => h j

theorem tendsto_mapInput (hm : ∀ i, ∃ j, 0 < M i j) {c : Point m} (hc : ∀ i, 0 < c i) :
    Tendsto (mapInput M c) (orthant n) (orthant m) := by
  refine tendsto_orthant_iff.mpr ⟨(eventually_pos _).mono fun _ hx i =>
    mul_pos (hc i) (monomial_pos hx _), ?_⟩
  apply tendsto_pi_nhds.mpr
  intro i
  have h j := (tendsto_coord j).rpow_const (Or.inr (NNReal.coe_nonneg (M i j)))
  obtain ⟨j, hj⟩ := hm i
  have he : (∏ k : Fin n, (0 : ℝ) ^ (M i k : ℝ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (Real.zero_rpow (NNReal.coe_pos.mpr hj).ne')
  simpa only [mapInput, monomial, he, mul_zero, Pi.zero_apply] using
    (tendsto_finsetProd Finset.univ fun j _ => h j).const_mul (c i)

end Dulac.Algebra
