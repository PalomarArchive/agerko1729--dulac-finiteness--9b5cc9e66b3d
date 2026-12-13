module

public import Dulac.Node.Chamber
public import Dulac.Node.Taylor
public import Dulac.SaddleNode.Fiber

@[expose] public section

/-!
# The normalization on a real section

Restore the original fibre scale and restrict to real coordinates.
The normalization itself can have complex values.
-/

noncomputable section

open Filter Topology

namespace Dulac.Node.Data

variable (D : Data) (S : ℝ)

def realPhi (p : ℝ × ℝ) : ℂ := (S : ℂ) * D.phi p.1 ((p.2 / S : ℝ) : ℂ)

theorem analytic_realPhi {p : ℝ × ℝ} (hx : (p.1 : ℂ) ∈ D.A.common) (hy : |p.2 / S| < 1 / 2) :
    AnalyticAt ℝ (D.realPhi S) p := by
  let f := fun p : ℝ × ℝ => ((p.1 : ℂ), ((p.2 / S : ℝ) : ℂ))
  have ha : AnalyticAt ℝ f p :=
    ((Complex.ofRealCLM.analyticAt _).comp analyticAt_fst).prod
      ((Complex.ofRealCLM.analyticAt _).comp (analyticAt_snd.div_const))
  have hb := D.analytic_phi (z := f p) hx (by simpa only [f, Complex.norm_real, Real.norm_eq_abs] using hy)
  exact analyticAt_const.mul ((hb.restrictScalars (𝕜 := ℝ)).comp ha)

theorem partials (hS : S ≠ 0) {x y : ℝ} (hx : (x : ℂ) ∈ D.A.common) (hy : |y / S| < 1 / 2) :
    fderiv ℝ (D.realPhi S) (x, y) (1, 0) = (S : ℂ) * deriv (fun z => D.phi z ((y / S : ℝ) : ℂ)) x ∧
      fderiv ℝ (D.realPhi S) (x, y) (0, 1) = deriv (D.phi x) ((y / S : ℝ) : ℂ) := by
  let u := ((y / S : ℝ) : ℂ)
  have hu : ‖u‖ < 1 / 2 := by simpa only [u, Complex.norm_real, Real.norm_eq_abs] using hy
  have ha := D.analytic_phi (z := ((x : ℂ), u)) hx hu
  have hb := (D.analytic_realPhi S (p := (x, y)) hx hy).differentiableAt.hasFDerivAt
  have h₁ : AnalyticAt ℂ (fun z : ℂ => D.phi z u) x :=
    ha.comp (f := fun z : ℂ => (z, u)) (analyticAt_id.prod analyticAt_const)
  have h₂ : AnalyticAt ℂ (D.phi x) u :=
    ha.comp (f := fun z : ℂ => ((x : ℂ), z)) (analyticAt_const.prod analyticAt_id)
  constructor
  · have hd := (h₁.differentiableAt.hasDerivAt.const_mul (S : ℂ)).comp_ofReal
    exact (hb.comp_hasDerivAt (f := fun z => (z, y)) x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).unique hd
  have hv : HasDerivAt (fun z : ℂ => z / (S : ℂ)) (1 / (S : ℂ)) y := (hasDerivAt_id _).div_const _
  have heq : u = (y : ℂ) / (S : ℂ) := Complex.ofReal_div _ _
  have hdu : HasDerivAt (D.phi x) (deriv (D.phi x) u) ((y : ℂ) / S) := heq ▸ h₂.differentiableAt.hasDerivAt
  have hd := ((hdu.comp (y : ℂ) hv).const_mul (S : ℂ)).comp_ofReal
  have he : (S : ℂ) * (deriv (D.phi x) u * (1 / (S : ℂ))) = deriv (D.phi x) u := by
    field_simp [Complex.ofReal_ne_zero.mpr hS]
  rw [he] at hd
  have hj : HasDerivAt (fun t => D.realPhi S (x, t)) (deriv (D.phi x) u) y := by
    simpa only [realPhi, Complex.ofReal_div, Function.comp_apply] using hd
  exact (hb.comp_hasDerivAt (f := fun z => (x, z)) y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))).unique hj

theorem real_equation (hS : S ≠ 0) {x y P B : ℝ} (hx : (x : ℂ) ∈ D.A.common) (hy : |y / S| < 1 / 2)
    (hp : (D.a : ℂ) + D.E.f x = P)
    (hb : (S : ℂ) * series (D.weights x) ((y / S : ℝ) : ℂ) = B) :
    fderiv ℝ (D.realPhi S) (x, y) (x ^ (D.A.k + 1), P * y + x ^ (D.A.k + 1) * B) =
      P • D.realPhi S (x, y) := by
  let u := ((y / S : ℝ) : ℂ)
  have he := D.equation hx (y := u) (by simpa only [u, Complex.norm_real, Real.norm_eq_abs] using hy)
  rw [hp] at he
  have hy' : (S : ℂ) * u = (y : ℂ) := by
    simp only [u, ← Complex.ofReal_mul, mul_div_cancel₀ _ hS]
  obtain ⟨ha, hc⟩ := D.partials S hS hx hy
  have hsplit (s t : ℝ) : (s, t) = s • ((1, 0) : ℝ × ℝ) + t • ((0, 1) : ℝ × ℝ) := by simp
  rw [hsplit (x ^ (D.A.k + 1)), map_add, map_smul, map_smul, ha, hc]
  simp only [realPhi, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow]
  change (x : ℂ) ^ (D.A.k + 1) * (S * deriv (fun z => D.phi z u) x) +
    (P * (y : ℂ) + (x : ℂ) ^ (D.A.k + 1) * (B : ℂ)) * deriv (D.phi x) u = P * (S * D.phi x u)
  rw [← hb, ← hy']
  change _ + (_ + _ * ((S : ℂ) * series (D.weights x) u)) * _ = _
  linear_combination (S : ℂ) * he

end Dulac.Node.Data
