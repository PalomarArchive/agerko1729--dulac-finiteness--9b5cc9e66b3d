module

public import Dulac.Node.FibreSeries
public import Dulac.Node.Problem
public import Dulac.Saddle.Taylor
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section

/-!
# Scaled analytic coefficients of a real prepared equation

An absolutely convergent Taylor series on a real bidisc supplies
holomorphic coefficient functions and a summable majorant. Scaling
the fibre variable by the Taylor radius makes that radius one.
-/

noncomputable section

open Filter Topology Metric

namespace Dulac.Node

namespace Taylor

variable (c : ℕ × ℕ → ℝ) (S : ℝ) (hS : 0 < S)

def upper (p : ℕ × ℕ) := |c p| * S ^ (p.1 + p.2) / S

def mass (n : ℕ) := ∑' i, upper c S (i, n)

def row (n i : ℕ) (x : ℂ) := (c (i, n) : ℂ) * x ^ i * (S : ℂ) ^ n / S

def coeff (n : ℕ) (x : ℂ) := ∑' i, row c S n i x

include hS in
theorem norm_row (n i : ℕ) {x : ℂ} (hx : ‖x‖ ≤ S) : ‖row c S n i x‖ ≤ upper c S (i, n) := by
  simp only [row, upper, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hS, pow_add]
  rw [← mul_assoc]
  gcongr

variable (hc : Summable (upper c S))

include hc hS in
theorem hol (n : ℕ) : DifferentiableOn ℂ (coeff c S n) (ball 0 S) :=
  Complex.differentiableOn_tsum_of_summable_norm (F := row c S n) (hc.prod_symm.prod_factor n)
    (fun _ => by unfold row; fun_prop) isOpen_ball
    (fun i _ hx => norm_row c S hS n i (mem_ball_zero_iff.mp hx).le)

include hc hS in
theorem norm_coeff (n : ℕ) {x : ℂ} (hx : ‖x‖ ≤ S) : ‖coeff c S n x‖ ≤ mass c S n := by
  have hm : Summable (fun i => upper c S (i, n)) := hc.prod_symm.prod_factor n
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => norm_row c S hS n i hx) hm
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun i => norm_row c S hS n i hx) hm)

include hS in
theorem value {x y z : ℝ} (h : HasSum (fun i => c i * Saddle.Taylor.monomial (x, S * y) i) z) :
    (S : ℂ) * series (fun n => coeff c S n x) y = z := by
  have ht := Complex.ofRealCLM.hasSum h
  let g := fun n i => (c (i, n) * Saddle.Taylor.monomial (x, S * y) (i, n) : ℝ)
  have hu : Summable (Function.uncurry (fun i n => (g n i : ℂ))) := ht.summable
  have he : ∑' n, ∑' i, (g n i : ℂ) = z := hu.tsum_comm.trans (hu.tsum_prod.symm.trans ht.tsum_eq)
  rw [← he, series, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [coeff, ← tsum_mul_right, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  simp only [row, g, Saddle.Taylor.monomial, Complex.ofReal_mul, Complex.ofReal_pow, mul_pow]
  field_simp [Complex.ofReal_ne_zero.mpr hS.ne']

end Taylor

theorem exists_problem {k : ℕ} (hk : 0 < k) {P : Polynomial ℝ} (hp : P.eval 0 ≠ 0)
    {B : ℝ × ℝ → ℝ} (hB : AnalyticAt ℝ B 0) :
    ∃ p : Problem, p.k = k ∧ (∀ x : ℝ, (p.a : ℂ) + p.E x = P.eval x) ∧
      ∀ x y : ℝ, |x| ≤ p.S → |y| ≤ 1 →
        (p.S : ℂ) * series (fun n => p.b n x) y = B (x, p.S * y) := by
  obtain ⟨S, hS, c, hc, he⟩ := Saddle.Taylor.analytic_series hB
  have hu : Summable (Taylor.upper c S) := hc.div_const S
  let Q := P.map Complex.ofRealHom
  have hv (x : ℝ) : Q.eval (x : ℂ) = ((P.eval x : ℝ) : ℂ) := Polynomial.eval_map_apply Complex.ofRealHom x
  let p : Problem :=
    { k := k
      rank := hk
      a := P.eval 0
      ne := hp
      E := fun x => Q.eval x - Q.eval 0
      diff := Q.differentiable.sub_const _
      zero := sub_self _
      S := S
      pos := hS
      b := Taylor.coeff c S
      hol := Taylor.hol c S hS hu
      mass := Taylor.mass c S
      norm_le := fun n _ hx => Taylor.norm_coeff c S hS hu n hx.le
      summable := hu.prod_symm.prod }
  refine ⟨p, rfl, ?_, ?_⟩
  · intro x
    change ((P.eval 0 : ℝ) : ℂ) + (Q.eval (x : ℂ) - Q.eval 0) = _
    rw [hv, show Q.eval 0 = ((P.eval 0 : ℝ) : ℂ) from hv 0]
    ring
  intro x y hx hy
  refine Taylor.value c S hS (he (x, S * y) ?_)
  change max |x| |S * y| ≤ S
  rw [abs_mul, abs_of_pos hS]
  exact max_le hx (mul_le_of_le_one_right hS.le hy)

end Dulac.Node
