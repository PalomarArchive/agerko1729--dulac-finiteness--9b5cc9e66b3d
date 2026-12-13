module

public import Dulac.Saddle.Taylor
public import Dulac.Saddle.Equation

@[expose] public section

/-! # Small coordinate sections give summable prepared Taylor data -/

noncomputable section

open Set Filter Topology

namespace Dulac.Saddle
open Axis

namespace Taylor

def scaled (c : Index → ℝ) (r : ℝ) (i : Index) := c i * r^(i.1+i.2+2)

lemma bound_scaled (c : Index → ℝ) {r R : ℝ} (hr : 0 ≤ r) (hR : 4*r ≤ R) (i : Index) :
    majorant (scaled c r) (1/2) i ≤ (|c i| * R^(i.1+i.2)) * R^2 := by
  let n := i.1+i.2+2
  have hi : i.2+2 ≤ n := by unfold n; omega
  have hn : ((i.2+2:ℕ):ℝ) ≤ 2^n := by
    exact_mod_cast hi.trans n.lt_two_pow_self.le
  have hp : (1+1/2:ℝ)^(i.2+2) ≤ 2^n :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (1+1/2:ℝ) ≤ 2) _).trans
      (pow_le_pow_right₀ (by norm_num) hi)
  unfold majorant scaled
  rw [abs_mul,abs_of_nonneg (pow_nonneg hr _)]
  calc
    _ ≤ |c i| * r^n * 2^n * 2^n := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hn (by positivity)) hp
        (by positivity) (by positivity)
    _ = |c i| * (4*r)^n := by
      rw [show 4*r = (r*2)*2 by ring,mul_pow,mul_pow]; ring
    _ ≤ |c i| * R^n := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hR _) (abs_nonneg _)
    _ = _ := by rw [show n = i.1+i.2+2 from rfl,pow_add,mul_assoc]

lemma scaled_eq (c : Index → ℝ) (r : ℝ) (z : Point) (i : Index) :
    scaled c r i * z.1^(i.1+1) * z.2^(i.2+1) =
      (r*z.1)*(r*z.2) * (c i * monomial (r • z) i) := by
  change c i * r^(i.1+i.2+2) * z.1^(i.1+1) * z.2^(i.2+1) =
    (r*z.1)*(r*z.2) * (c i * ((r*z.1)^i.1 * (r*z.2)^i.2))
  simp only [pow_add,mul_pow,pow_one]
  ring

end Taylor

/-- Rescaling an analytic error divisible by `xy` gives prepared data,
with margin beyond the entire passage rectangle. -/
theorem rescale {g : Point → ℝ} (hg : AnalyticAt ℝ g 0) :
    ∃ R > 0, ∀ r : ℝ, 0 < r → r < R → ∃ h : Prepared, h.δ = 1/2 ∧
      ∀ z : Point, ‖z‖ ≤ 2 → h.perturb z.1 z.2 = (r*z.1)*(r*z.2)*g (r • z) := by
  obtain ⟨R,hR,c,hc,he⟩ := Taylor.analytic_series hg
  refine ⟨R/4,by positivity,?_⟩
  intro r hr hb
  have hle : 4*r ≤ R := by linarith
  have hh : Summable (majorant (Taylor.scaled c r) (1/2)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by unfold majorant; positivity)
      (Taylor.bound_scaled c hr.le hle) (hc.mul_right (R^2))
  let h : Prepared := ⟨Taylor.scaled c r,1/2,by norm_num,by norm_num,hh⟩
  refine ⟨h,rfl,?_⟩
  intro z hz
  have hz' : ‖r • z‖ ≤ R := by
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    exact (mul_le_mul_of_nonneg_left hz hr.le).trans (by linarith)
  have hs := (he (r • z) hz').mul_left ((r*z.1)*(r*z.2))
  change (∑' i, Taylor.scaled c r i * z.1^(i.1+1) * z.2^(i.2+1)) = _
  simp_rw [Taylor.scaled_eq]
  exact hs.tsum_eq

end Dulac.Saddle
