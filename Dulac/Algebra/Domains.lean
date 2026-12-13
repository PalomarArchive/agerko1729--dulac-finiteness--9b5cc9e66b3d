module

public import Dulac.Algebra.Identity
public import Dulac.Recovery.Winding
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

/-!
# Independent winding cores and common angular region (4.5)

These are sets in the centred logarithmic coordinates. The direction only enters
when evaluating a function at an unrotated orthant point.
-/

open Filter Topology
open scoped NNReal

namespace Dulac.Algebra

variable {n : ℕ}

theorem norm_le_of_smaller_im {u v : ℂ} (he : u.re = v.re) (hl : |u.im| ≤ |v.im|) :
    ‖u‖ ≤ ‖v‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  apply Real.sqrt_le_sqrt
  rw [Complex.normSq_apply, Complex.normSq_apply, he, add_le_add_iff_left]
  simpa only [abs_mul_abs_self] using (mul_self_le_mul_self (abs_nonneg _) hl)

theorem core_smaller_im (p : Recovery.Core) {u v : ℂ} (hv : v ∈ p.domain)
    (he : u.re = v.re) (hl : |u.im| ≤ |v.im|) : u ∈ p.domain := by
  have h : p.L < u.re := he.symm ▸ hv.1
  have hlog := Real.log_le_log ((p.Lpos.trans h).trans_le (Complex.re_le_norm _))
    (norm_le_of_smaller_im he hl)
  refine ⟨h, hv.2.trans_le ?_⟩
  rw [Recovery.Core.gain, Recovery.Core.gain, he]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub_right hlog _) p.pos.le) _

/-- An explicit sufficient lower bound on the real part for a prescribed imaginary part. -/
theorem core_mem_of_re (p : Recovery.Core) {z : ℂ}
    (h : p.L + p.κ * |z.im| / (p.L - p.κ) < z.re) : z ∈ p.domain := by
  have hp := sub_pos.mpr p.lt
  have hL : p.L < z.re :=
    (le_add_of_nonneg_right (div_nonneg (mul_nonneg p.pos.le (abs_nonneg _)) hp.le)).trans_lt h
  have hr := p.Lpos.trans hL
  have hn := hr.trans_le (Complex.re_le_norm z)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hn p.Lpos)
  rw [Real.log_div hn.ne' p.Lpos.ne', ← div_self p.Lpos.ne', ← sub_div] at hlog
  have hnorm := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_pos hr] at hnorm
  have h₁ := mul_le_mul_of_nonneg_left
    (((le_div_iff₀ p.Lpos).mp hlog).trans (sub_le_sub_right hnorm _)) p.pos.le
  have h₂ : p.κ * |z.im| < (z.re - p.L) * (p.L - p.κ) :=
    (div_lt_iff₀ hp).mp (by linarith)
  refine ⟨hL, ?_⟩
  unfold Recovery.Core.gain
  apply (mul_pos_iff_of_pos_right p.Lpos).mp
  linarith

/-- Imaginary contraction together with inclusion of the real ray suffices for
path connectedness. This applies to both kinds of domains in (4.5). -/
theorem pathConnected_of_smaller_im (L : Point n) {U : Set (CPoint n)}
    (hp : ∀ z ∈ U, ∀ i, L i < (z i).re)
    (hr : ∀ x, (∀ i, L i < x i) → ofR x ∈ U)
    (hm : ∀ z ∈ U, ∀ w, (∀ i, (w i).re = (z i).re) →
      (∀ i, |(w i).im| ≤ |(z i).im|) → w ∈ U) : IsPathConnected U := by
  let x : Point n := fun i => L i + 1
  have hx : ∀ i, L i < x i := fun _ => lt_add_one _
  refine ⟨ofR x, hr x hx, fun z hz => ?_⟩
  apply JoinedIn.trans (y := ofR (re z))
  · apply JoinedIn.of_segment_subset
    rintro w ⟨a, b, ha, hb, hab, rfl⟩
    have he : a • ofR x + b • ofR (re z) = ofR (a • x + b • re z) := by
      ext i
      simp [ofR]
    rw [he]
    exact hr _ (fun i => convex_Ioi (L i) (hx i) (hp z hz i) ha hb hab)
  · apply JoinedIn.of_segment_subset
    rintro w ⟨a, b, ha, hb, hab, rfl⟩
    refine hm z hz _ (fun i => ?_) (fun i => ?_)
    · simp only [Pi.add_apply, Pi.smul_apply, Complex.add_re, Complex.smul_re, ofR, re,
        Complex.ofReal_re, smul_eq_mul, ← add_mul, hab, one_mul]
    · simp only [Pi.add_apply, Pi.smul_apply, Complex.add_im, Complex.smul_im, ofR,
        Complex.ofReal_im, smul_eq_mul, mul_zero, zero_add, abs_mul, abs_of_nonneg hb]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)

/-- The components of chamber data determining the domain, as in (4.5).
Here it suffices to require a positive angular margin. -/
structure Region (n : ℕ) where
  core : Fin n → Recovery.Core
  weights : Finset (Exponent n)
  θ : ℝ
  angle_pos : 0 < θ

namespace Region

variable (A : Region n)

noncomputable def angle (k : Exponent n) (d : Point n) : ℝ :=
  ∑ i, (k i : ℝ) * |d i|

def admissible (d : Point n) : Prop := ∀ k ∈ A.weights, angle k d < A.θ

def base : Set (CPoint n) := {T | ∀ i, T i ∈ (A.core i).domain}

def common : Set (CPoint n) := {T | T ∈ A.base ∧ A.admissible (im T)}

theorem isOpen_base : IsOpen A.base := by
  refine isOpen_iff_mem_nhds.mpr fun T hT => eventually_all.mpr fun i => ?_
  exact (continuous_apply i).continuousAt ((A.core i).isOpen_domain.mem_nhds (hT i))

@[fun_prop] theorem continuous_angle (k : Exponent n) : Continuous (angle k) := by
  unfold angle
  fun_prop

theorem isOpen_common : IsOpen A.common := by
  refine isOpen_iff_mem_nhds.mpr fun T hT => ?_
  have hb : ∀ᶠ z in 𝓝 T, z ∈ A.base := A.isOpen_base.mem_nhds hT.1
  exact hb.and ((eventually_all_finset A.weights).mpr fun k hk =>
    ((continuous_angle k).comp continuous_im).continuousAt (gt_mem_nhds (hT.2 k hk)))

theorem real_mem {x : Point n} (hx : ∀ i, (A.core i).L < x i) : ofR x ∈ A.common :=
  ⟨fun i => (A.core i).real_mem (hx i), fun _ _ => by simpa [angle, im, ofR] using A.angle_pos⟩

theorem angle_mono {u v : Point n} (k : Exponent n) (hi : ∀ i, |u i| ≤ |v i|) :
    angle k u ≤ angle k v :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i) (k i).property

theorem isPathConnected_common : IsPathConnected A.common := by
  refine pathConnected_of_smaller_im (fun i => (A.core i).L)
    (fun _ hz i => (hz.1 i).1) (fun _ hx => A.real_mem hx) ?_
  intro z hz w hr hi
  exact ⟨fun i => core_smaller_im _ (hz.1 i) (hr i) (hi i),
    fun k hk => (angle_mono k hi).trans_lt (hz.2 k hk)⟩

/-- Centred logarithmic coordinates of an unrotated positive real point. -/
noncomputable def coords (d x : Point n) : CPoint n :=
  fun i => ⟨-Real.log (x i), d i⟩

@[simp] theorem im_coords (d x : Point n) : im (coords d x) = d := rfl

/-- Lemma 4.15. The box size for the base depends only on the cores and direction. -/
theorem eventually_base (d : Point n) : ∀ᶠ x in orthant n, coords d x ∈ A.base := by
  refine eventually_all.mpr fun i => ?_
  let p := A.core i
  let r := p.L + p.κ * |d i| / (p.L - p.κ)
  refine eventually_orthant.mpr ⟨Real.exp (-r), Real.exp_pos _, fun x hx => ?_⟩
  apply core_mem_of_re
  change r < -Real.log (x i)
  have := (Real.log_lt_iff_lt_exp (hx i).1).mpr (hx i).2
  linarith

theorem eventually_common {d : Point n} (hd : A.admissible d) :
    ∀ᶠ x in orthant n, coords d x ∈ A.common :=
  (A.eventually_base d).mono fun _ h => ⟨h, hd⟩

theorem admissible_of_box {d : Point n} {ε : ℝ} (hd : d ∈ box n ε)
    (h : ∀ k ∈ A.weights, ε * ∑ i, (k i : ℝ) < A.θ) : A.admissible d := by
  intro k hk
  refine lt_of_le_of_lt ?_ (h k hk)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_of_pos (hd i).1, mul_comm]
  exact mul_le_mul_of_nonneg_right (hd i).2.le (k i).property

end Region
end Dulac.Algebra
