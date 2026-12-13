module

public import Dulac.Summability.Family
public import Dulac.Summability.ParamIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-! # Bounded holomorphic primitives on the graded directional domains -/

noncomputable section

open Set Filter Topology MeasureTheory Metric

namespace Dulac.Summability

lemma Domain.shrink (A : Domain) {l : ℕ} {z : ℂ} (hz : z ∈ A.dom l)
    {s : ℝ} (hs : s ∈ Icc 0 1) : (s:ℂ)*z ∈ A.dom l := by
  rcases hs.1.eq_or_lt with rfl | hp
  · simpa using (show (0:ℂ) ∈ A.dom l from Or.inr (A.zero_mem_disk l))
  rcases hz with hz | hz
  · left
    have he (b : ℝ) : Domain.proj b (A.coord ((s:ℂ)*z)) =
        (s^A.k)⁻¹ * Domain.proj b (A.coord z) := by
      simp only [Domain.coord,mul_pow,mul_inv,←Complex.ofReal_pow,←Complex.ofReal_inv,
        Domain.proj,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
      ring
    have hh (b : ℝ) (h : A.L < Domain.proj b (A.coord z)) :
        A.L < Domain.proj b (A.coord ((s:ℂ)*z)) := by
      rw [he]
      exact h.trans_le (le_mul_of_one_le_left (A.Lpos.trans h).le
        ((one_le_inv₀ (pow_pos hp _)).mpr (pow_le_one₀ hp.le hs.2)))
    exact hz.imp (hh _) (hh _)
  · right
    have he : ‖(s:ℂ)*z‖ ≤ ‖z‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) he _)
      (mul_nonneg A.Lpos.le (by positivity))) hz

def radialIntegral (f : ℂ → ℂ) (z : ℂ) : ℂ := ∫ t in 0..1, z * f ((t:ℂ)*z)

lemma radial_deriv {U : Set ℂ} (ho : IsOpen U)
    (hs : ∀ z ∈ U, ∀ t ∈ Icc (0:ℝ) 1, (t:ℂ)*z ∈ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (radialIntegral f) (f z) z := by
  let D (x : ℂ) := f x + x * deriv f x
  have ha := hf.analyticOnNhd ho
  have hd (x : ℂ) (hx : x ∈ U) : ContinuousAt D x :=
    (ha x hx).continuousAt.add (continuousAt_id.mul (ha x hx).deriv.continuousAt)
  let F (x : ℂ) (t : ℝ) := x * f ((t:ℂ)*x)
  let G (x : ℂ) (t : ℝ) := D ((t:ℂ)*x)
  have hF (x : ℂ) (hx : x ∈ U) : ContinuousOn (F x) (Icc 0 1) := by
    intro t ht
    exact (continuousAt_const.mul ((ha _ (hs _ hx _ ht)).continuousAt.comp_of_eq
      ((Complex.continuous_ofReal.continuousAt (x := t)).mul (continuousAt_const (y := x))) rfl)).continuousWithinAt
  have hG (x : ℂ) (hx : x ∈ U) : ContinuousOn (G x) (Icc 0 1) := by
    intro t ht
    exact ((hd _ (hs _ hx _ ht)).comp_of_eq
      ((Complex.continuous_ofReal.continuousAt (x := t)).mul (continuousAt_const (y := x))) rfl).continuousWithinAt
  have hD (x : ℂ) (hx : x ∈ U) (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivAt (fun y ↦ F y t) (G x t) x := by
    have hi := (hasDerivAt_id x).mul ((ha _ (hs _ hx _ ht)).differentiableAt.hasDerivAt.comp x
      ((hasDerivAt_id x).const_mul (t:ℂ)))
    have he : G x t = 1*f ((t:ℂ)*x) + x * (deriv f ((t:ℂ)*x) * ((t:ℂ)*1)) := by
      unfold G D; ring
    rw [he]; exact hi
  have hc : ContinuousOn G.uncurry (U ×ˢ Icc 0 1) := by
    intro v hv
    have hi : ContinuousAt (fun v : ℂ × ℝ ↦ (v.2:ℂ)*v.1) v := by fun_prop
    exact ((hd _ (hs _ hv.1 _ hv.2)).comp_of_eq hi rfl).continuousWithinAt
  have hi := (integral_derivative (a := 0) (b := 1) (F := F) (D := G) (ho.mem_nhds hz)
    (by rwa [uIcc_of_le zero_le_one]) (by rwa [uIcc_of_le zero_le_one])
    (by rwa [uIcc_of_le zero_le_one])).2
  have hE (t : ℝ) (ht : t ∈ uIcc 0 1) :
      HasDerivAt (fun u : ℝ ↦ (u:ℂ)*f ((u:ℂ)*z)) (G z t) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hh := (hasDerivAt_id (t:ℂ)).mul ((ha _ (hs _ hz _ ht)).differentiableAt.hasDerivAt.comp
      (t:ℂ) ((hasDerivAt_id (t:ℂ)).mul_const z))
    have he : G z t = 1*f ((t:ℂ)*z) + (t:ℂ)*(deriv f ((t:ℂ)*z)*(1*z)) := by
      unfold G D; ring
    rw [he]; exact hh.comp_ofReal
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hE
    ((hG z hz).intervalIntegrable_of_Icc zero_le_one)
  simp only [Complex.ofReal_one,Complex.ofReal_zero,one_mul,zero_mul,sub_zero] at hI
  rw [hI] at hi
  exact hi

theorem Domain.radius_le (A : Domain) {l : ℕ} {z : ℂ} (hz : z ∈ A.dom l)
    {R : ℝ} (hR : 0 ≤ R) (hL : 2 ≤ A.L*R^A.k) : ‖z‖ ≤ R := by
  by_contra! h
  exact (not_le_of_gt (A.norm_bound hz)) (hL.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR h.le _) A.Lpos.le))

variable {A : Domain} {R r : ℝ} (hR : 0 ≤ R) (hL : 2 ≤ A.L*R^A.k)

def Piece.primitive {l : ℕ} (p : Piece (A.dom l)) : Piece (A.dom l) where
  f := radialIntegral p.f
  diff z hz := (radial_deriv (A.isOpen_dom l) (fun _ h _ ht ↦ A.shrink h ht)
    p.diff hz).differentiableAt.differentiableWithinAt
  bound := R*p.bound
  norm_le z hz := by
    have hh (t : ℝ) (ht : t ∈ uIoc 0 1) : ‖z * p.f ((t:ℂ)*z)‖ ≤ R*p.bound := by
      rw [uIoc_of_le zero_le_one] at ht
      rw [norm_mul]
      exact mul_le_mul (A.radius_le hz hR hL) (p.norm_le _ (A.shrink hz ⟨ht.1.le,ht.2⟩))
        (norm_nonneg _) hR
    simpa [radialIntegral] using intervalIntegral.norm_integral_le_of_norm_le_const hh

theorem Piece.hasDerivAt_primitive {l : ℕ} (p : Piece (A.dom l)) {z : ℂ} (hz : z ∈ A.dom l) :
    HasDerivAt (p.primitive hR hL).f (p.f z) z :=
  radial_deriv (A.isOpen_dom l) (fun _ h _ ht ↦ A.shrink h ht) p.diff hz

namespace Family

variable (p : Family A r)

def primitive : Family A r where
  grows := p.grows
  term l := (p.term l).primitive hR hL
  summable := by
    change Summable (fun l ↦ r^l * (R * (p.term l).bound))
    simpa only [mul_left_comm R] using p.summable.mul_left R

@[simp] lemma cost_primitive : (p.primitive hR hL).cost = R*p.cost := by
  change (∑' l, r^l * (R * (p.term l).bound)) = R * ∑' l, r^l * (p.term l).bound
  rw [←tsum_mul_left]
  exact tsum_congr fun _ ↦ mul_left_comm _ _ _

@[simp] lemma primitive_zero : (p.primitive hR hL).value 0 = 0 := by
  change (∑' l, radialIntegral (p.term l).f 0) = 0
  simp [radialIntegral]

theorem hasDerivAt_primitive {z : ℂ} (hz : z ∈ A.common) :
    HasDerivAt (p.primitive hR hL).value (p.value z) z := by
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp A.isOpen_common z hz
  have h₀ := mem_ball_self (x := z) hε
  exact hasDerivAt_tsum_of_isPreconnected p.summable_bound isOpen_ball
    (convex_ball z ε).isPreconnected
    (fun l x hx ↦ (p.term l).hasDerivAt_primitive hR hL (Or.inl (he hx)))
    (fun l x hx ↦ (p.term l).norm_le x (Or.inl (he hx))) h₀
    ((p.primitive hR hL).summable_norm hz).of_norm h₀

end Family

end Dulac.Summability
