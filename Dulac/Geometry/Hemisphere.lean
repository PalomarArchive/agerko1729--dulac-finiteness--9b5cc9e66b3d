module

public import Dulac.Geometry.Projection
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The upper hemisphere as an analytic chart on the sphere
-/

namespace Dulac.Geometry

open Set Function

noncomputable section

theorem isCompact_sphere : IsCompact sphere := by
  have hc : IsClosed sphere := isClosed_eq (by unfold dot; fun_prop) continuous_const
  let J := Icc (-1 : ℝ) 1
  have hJ : IsCompact J := isCompact_Icc
  apply (hJ.prod (hJ.prod hJ)).of_isClosed_subset hc
  rintro ⟨x,y,z⟩ hs
  change x*x+y*y+z*z = 1 at hs
  change (-1 ≤ x ∧ x ≤ 1) ∧ (-1 ≤ y ∧ y ≤ 1) ∧ (-1 ≤ z ∧ z ≤ 1)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]

def upper : Set Space := {v ∈ sphere | 0 < v.2.2}

def weight (p : Plane) := 1 + p.1^2 + p.2^2

theorem weight_pos (p : Plane) : 0 < weight p := by unfold weight; positivity

/-- Positive reciprocal square root, expressed using log for analyticity. -/
def height (p : Plane) := Real.exp (-(Real.log (weight p)) / 2)

theorem height_pos (p : Plane) : 0 < height p := Real.exp_pos _

theorem height_square (p : Plane) : height p ^ 2 = (weight p)⁻¹ := by
  unfold height
  rw [pow_two, ← Real.exp_add, add_halves, Real.exp_neg, Real.exp_log (weight_pos p)]

theorem analytic_height (p : Plane) : AnalyticAt ℝ height p := by
  have h : AnalyticAt ℝ weight p :=
    (analyticAt_const.add (analyticAt_fst.pow 2)).add (analyticAt_snd.pow 2)
  have hlog : AnalyticAt ℝ (fun u => Real.log (weight u)) p := (analyticAt_log (weight_pos p)).comp h
  have hdiv : AnalyticAt ℝ (fun u => -Real.log (weight u) / 2) p := hlog.neg.div_const
  exact hdiv.rexp'

def embed (p : Plane) : Space := (height p * p.1, height p * p.2, height p)

theorem analytic_embed (p : Plane) : AnalyticAt ℝ embed p :=
  ((analytic_height p).mul analyticAt_fst).prod
    (((analytic_height p).mul analyticAt_snd).prod (analytic_height p))

theorem analytic_proj {v : Space} (hz : v.2.2 ≠ 0) : AnalyticAt ℝ proj v := by
  have hx : AnalyticAt ℝ (fun u : Space => u.1) v := analyticAt_fst
  have hy : AnalyticAt ℝ (fun u : Space => u.2.1) v := analyticAt_fst.comp analyticAt_snd
  have hz' : AnalyticAt ℝ (fun u : Space => u.2.2) v := analyticAt_snd.comp analyticAt_snd
  exact (hx.div hz' hz).prod (hy.div hz' hz)

theorem embed_upper (p : Plane) : embed p ∈ upper := by
  refine ⟨?_, height_pos p⟩
  change dot (embed p) (embed p) = 1
  calc
    _ = height p ^ 2 * weight p := by unfold dot embed weight; ring
    _ = 1 := by rw [height_square, inv_mul_cancel₀ (weight_pos p).ne']

@[simp] theorem proj_embed (p : Plane) : proj (embed p) = p := by
  simp [proj, embed, (height_pos p).ne']

theorem embed_injective : Injective embed := LeftInverse.injective proj_embed

theorem height_proj {v : Space} (hv : v ∈ upper) : height (proj v) = v.2.2 := by
  have hs : dot v v = 1 := hv.1
  unfold dot at hs
  have hz : 0 < v.2.2 := hv.2
  have hw : weight (proj v) = (v.2.2 ^ 2)⁻¹ := by
    simp only [weight, proj]
    field_simp
    nlinarith only [hs]
  have he := height_square (proj v)
  rw [hw, inv_inv] at he
  nlinarith [height_pos (proj v)]

theorem embed_proj {v : Space} (hv : v ∈ upper) : embed (proj v) = v := by
  have hz : v.2.2 ≠ 0 := hv.2.ne'
  unfold embed
  rw [height_proj hv]
  simp [proj, mul_div_cancel₀ _ hz]

theorem proj_injOn : InjOn proj upper :=
  fun _ hx _ hy he => (embed_proj hx).symm.trans ((congrArg embed he).trans (embed_proj hy))

theorem rate_height_pos (n : ℕ) (p : Plane) : 0 < rate n (height p) :=
  div_pos (pow_pos (height_pos p) _) (pow_pos (height_pos p) _)

theorem rate_height_continuous (n : ℕ) : Continuous (fun p => rate n (height p)) := by
  have hc : Continuous height := continuous_iff_continuousAt.mpr fun p =>
    (analytic_height p).continuousAt
  exact (hc.pow n).div (hc.pow 2) (fun p => pow_ne_zero 2 (height_pos p).ne')

variable {P Q : Poly} {γ : ℝ → Plane} {t : ℝ}

theorem Form.deriv_embed (w : Form P Q)
    (hγ : HasDerivAt γ (rate w.degree (height (γ t)) • field P Q (γ t)) t) :
    HasDerivAt (embed ∘ γ) (w.velocity (embed (γ t))) t := by
  have hd := ((analytic_embed (γ t)).differentiableAt.comp t hγ.differentiableAt).hasDerivAt
  have hu := embed_upper (γ t)
  have ht := tangent_of_sphere hd (fun a => (embed_upper (γ a)).1)
  have hp := proj_deriv hd hu.2.ne'
  have he : proj ∘ (embed ∘ γ) = γ := funext fun a => proj_embed (γ a)
  rw [he] at hp
  have hj := w.jac_velocity hu.1 hu.2.ne'
  rw [proj_embed] at hj
  have h := jac_inj hu.1 hu.2.ne' ht (w.tangent _) ((hp.unique hγ).trans hj.symm)
  exact hd.congr_deriv h

end
end Dulac.Geometry
