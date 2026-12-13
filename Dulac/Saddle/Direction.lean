module

public import Dulac.Summability.Family
public import Dulac.Algebra.Projection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section

/-!
# Directional domains contain the weighted winding domains

The direction is positive, so the two oblique half-planes in the
reciprocal coordinate contain a sector wider than a half-plane.
-/

noncomputable section

open Set Filter Topology
open scoped NNReal

namespace Dulac.Summability
open Dulac.Algebra

def physical (d : ℝ) (z : ℂ) := Complex.exp ((d:ℂ)*Complex.I-z)

lemma norm_physical (d : ℝ) (z : ℂ) : ‖physical d z‖ = Real.exp (-z.re) := by
  simp [physical,Complex.norm_exp]

lemma physical_real {x : ℝ} (hx : 0 < x) (d : ℝ) : physical d ⟨-Real.log x,d⟩ = x := by
  unfold physical
  rw [show (d:ℂ)*Complex.I-⟨-Real.log x,d⟩ = (Real.log x:ℂ) by apply Complex.ext <;> simp,
    ←Complex.ofReal_exp,Real.exp_log hx]

private def hcos (b t : ℝ) := Real.cos t - b * Real.sin t

private lemma hcos_pos {b t : ℝ} (h : t + Real.arctan b ∈ Ioo (-(Real.pi/2)) (Real.pi/2)) :
    0 < hcos b t := by
  have hh := Real.cos_pos_of_mem_Ioo h
  rw [Real.cos_add] at hh
  have hp := Real.cos_arctan_pos b
  have he := Real.tan_arctan b
  rw [Real.tan_eq_sin_div_cos,div_eq_iff hp.ne'] at he
  rw [he] at hh
  exact (mul_pos_iff_of_pos_right hp).mp (by unfold hcos; nlinarith only [hh])

namespace Domain
variable (A : Domain)

/-- Directions covered by one data set form an interval with fixed upper endpoint. -/
def CanRotate (d : ℝ) : Prop :=
  2*Real.arctan A.a < (A.k:ℝ)*d ∧ (A.k:ℝ)*d < Real.pi/8

lemma angle_pos {d : ℝ} (hd : A.CanRotate d) : 0 < (A.k:ℝ)*d :=
  (mul_pos (by norm_num) (Real.arctan_pos.mpr A.pos)).trans hd.1

def width (d : ℝ) := Real.pi/2 + A.k*d/2

lemma width_pos {d : ℝ} (hd : A.CanRotate d) : Real.pi/2 < A.width d := by
  unfold width; linarith [A.angle_pos hd]

private lemma angular_margin {d : ℝ} (hd : A.CanRotate d) :
    ∃ ε > 0, ∀ t : ℝ, |t| ≤ A.width d →
      ε ≤ hcos A.a (t - A.k*d) ∨ ε ≤ hcos 1 (t - A.k*d) := by
  let F (t : ℝ) := max (hcos A.a (t - A.k*d)) (hcos 1 (t - A.k*d))
  have hc : Continuous F := by unfold F hcos; fun_prop
  have hp : 0 < A.width d := (half_pos Real.pi_pos).trans (A.width_pos hd)
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (neg_le_self hp.le)) hc.continuousOn
  have hF : 0 < F x := by
    unfold F
    change -A.width d ≤ x ∧ x ≤ A.width d at hx
    unfold width at hx
    rcases le_total 0 (x-A.k*d) with h | h
    · refine (hcos_pos ?_).trans_le (le_max_left _ _)
      constructor <;> linarith [hd.1,Real.arctan_pos.mpr A.pos,Real.pi_pos]
    · refine (hcos_pos ?_).trans_le (le_max_right _ _)
      rw [Real.arctan_one]
      constructor <;> linarith [hd.2,Real.pi_pos]
  exact ⟨F x,hF,fun t ht ↦ le_max_iff.mp (hm (abs_le.mp ht))⟩

private lemma physical_projection (d b : ℝ) (z : ℂ) :
    proj b (A.coord (physical d z)) = Real.exp (A.k*z.re) * hcos b (A.k*z.im - A.k*d) := by
  have he : A.coord (physical d z) = Complex.exp ((A.k:ℂ) * (z - d*Complex.I)) := by
    rw [coord,physical,←Complex.exp_nat_mul,←Complex.exp_neg]
    congr 1
    ring
  rw [he]
  simp [proj,hcos,Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im,mul_sub]
  ring

def weight (k : ℕ) : Exponent 1 := fun _ ↦ k

def region (d : ℝ) (hd : A.CanRotate d) (L : ℝ) (hL : 1 < L) : Region 1 :=
  ⟨fun _ ↦ ⟨L,1,zero_lt_one,hL⟩,{weight A.k},A.width d,
    (half_pos Real.pi_pos).trans (A.width_pos hd)⟩

private lemma disk_margin {L T : ℝ} (hL : A.L < Real.exp (A.k*L))
    (l : ℕ) (hT : Region.logIndex l ≤ A.k * (T-L)) :
    A.L * ((l:ℝ)+1) * Real.exp (-T)^A.k < 1 := by
  have he := Real.exp_le_exp.mpr hT
  rw [Region.logIndex,Real.exp_log (by positivity)] at he
  calc
    _ < Real.exp (A.k*L) * Real.exp (A.k*(T-L)) * Real.exp (-T)^A.k := by
      exact mul_lt_mul_of_pos_right
        ((mul_lt_mul_of_pos_right hL (by positivity)).trans_le
          (mul_le_mul_of_nonneg_left he (by positivity))) (by positivity)
    _ = 1 := by
      rw [←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,show
        (A.k:ℝ)*L + A.k*(T-L) + A.k*(-T) = 0 by ring,Real.exp_zero]

/-- Both the summand domain and the full circle for its pure-power
expansion admit the same baseline. -/
theorem winding_domains {d : ℝ} (hd : A.CanRotate d) :
    ∃ L : ℝ, ∃ hL : 1 < L, let B := A.region d hd L hL
      (∀ l z, z ∈ B.summand l → physical d (z 0) ∈ A.dom l) ∧
      ∀ l : ℕ, A.L * ((l:ℝ)+1) * Real.exp (-(B.deepCore l 0).L)^A.k < 1 := by
  obtain ⟨ε,hε,he⟩ := A.angular_margin hd
  have hk : 0 < (A.k:ℝ) := Nat.cast_pos.mpr A.rank
  have ht : Tendsto (fun x : ℝ ↦ Real.exp (A.k*x)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hk)
  obtain ⟨L,hL,hl,hl'⟩ := ((eventually_gt_atTop (1:ℝ)).and
    ((ht.eventually (eventually_gt_atTop A.L)).and (ht.eventually (eventually_gt_atTop (A.L/ε))))).exists
  let B := A.region d hd L hL
  refine ⟨L,hL,?_,?_⟩
  · intro l z hz
    have hb := hz.1 0
    have hi : L < (z 0).re := hb.1
    rcases hz.2 (weight A.k) (Finset.mem_singleton_self _) with h₁ | h₂
    · left
      have hangle : |(A.k:ℝ)*(z 0).im| ≤ A.width d := by
        simpa [Region.angle,Fin.sum_univ_one,weight,abs_mul,region,Algebra.im] using h₁.le
      have hp (b : ℝ) (hh : ε ≤ hcos b (A.k*(z 0).im - A.k*d)) :
          A.L < proj b (A.coord (physical d (z 0))) := by
        rw [A.physical_projection]
        exact ((div_lt_iff₀ hε).mp hl').trans_le (mul_le_mul
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi.le hk.le)) hh hε.le (by positivity))
      exact (he _ hangle).imp (hp _) (hp _)
    · right
      have hm := (height_spec (B.core 0).pos ((core_iff_height _ _).mp hb).1).2.1
      have hh : Region.logIndex l ≤ (A.k:ℝ) * ((z 0).re-L) := by
        simp only [Region.radial,Fin.sum_univ_one,weight,NNReal.coe_natCast] at h₂
        exact h₂.le.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hm L) hk.le)
      change A.L * ((l:ℝ)+1) * ‖physical d (z 0)‖ ^ A.k < 1
      rw [norm_physical]
      exact A.disk_margin hl l hh
  · intro l
    apply A.disk_margin hl l
    simp [Region.deepCore,Region.coreOrder,region,weight,hk.ne']

end Domain
end Dulac.Summability
