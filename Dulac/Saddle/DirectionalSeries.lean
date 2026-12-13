module

public import Dulac.Saddle.Direction
public import Dulac.Algebra.Terms
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

/-! # Taylor coefficients on the shrinking discs of directional families -/

noncomputable section

open Set Filter Topology Dulac.Algebra Dulac.Recovery
open scoped NNReal BoundedContinuousFunction

namespace Dulac.Summability

variable {U : Set ℂ} {A : Domain} {l : ℕ}

def Piece.coeff (p : Piece U) (n : ℕ) : ℂ := (n.factorial:ℂ)⁻¹ * iteratedDeriv n p.f 0

@[simp] lemma Piece.coeff_zero (p : Piece U) : p.coeff 0 = p.f 0 := by simp [coeff]

theorem Piece.taylor (p : Piece (A.dom l)) {z : ℂ} (hz : z ∈ A.disk l) :
    HasSum (fun n ↦ p.coeff n * z^n) (p.f z) := by
  have he : ∀ᶠ r in 𝓝 ‖z‖, A.L * ((l:ℝ)+1) * r^A.k < 1 :=
    (continuousAt_const.mul (continuousAt_id.pow A.k)).eventually_lt continuousAt_const hz
  obtain ⟨r,hr,hm⟩ := ((show ∀ᶠ r in 𝓝[>] ‖z‖, ‖z‖ < r from self_mem_nhdsWithin).and
    (nhdsWithin_le_nhds he)).exists
  have hs : Metric.ball 0 r ⊆ A.dom l := by
    intro w hw
    right
    have hi : ‖w‖ < r := by simpa using hw
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hi.le _) (mul_nonneg A.Lpos.le (by positivity))) hm
  have hsum := Complex.hasSum_taylorSeries_on_ball (p.diff.mono hs)
    (show z ∈ Metric.ball 0 r by simpa using hr)
  simpa only [sub_zero,smul_eq_mul,Piece.coeff,mul_right_comm,mul_assoc] using hsum

def integers : Grids 1 := fun _ ↦ Grid.generated (fun _ : Unit ↦ 1) (fun _ ↦ zero_lt_one)

lemma integers_generated (i : Fin 1) : (integers i).FG := Grid.FG.of_generated _ _

def degree (n : ℕ) : Algebra.Index integers :=
  ⟨fun _ ↦ n,fun _ ↦ ⟨fun _ ↦ n,by simp [Grid.count]⟩⟩

lemma degree_inj {m n : ℕ} : (degree m).val = (degree n).val ↔ m = n := by
  constructor
  · intro h
    have hi : (m:ℝ≥0) = n := congrFun h 0
    exact_mod_cast hi
  · rintro rfl; rfl

private lemma physical_power (d : ℝ) (z : ℂ) (n : ℕ) :
    physical d z ^ n = (phase n d)⁻¹ * power n z := by
  unfold physical phase power
  rw [←Complex.exp_nat_mul,←Complex.exp_neg,←Complex.exp_add,Complex.ofReal_natCast]
  congr 1
  ring

namespace Piece
variable (p : Piece (A.dom l)) (B : Region 1) (d : ℝ)

def mono (n : ℕ) : ProductSer B integers :=
  ProductSer.term B (degree n) ((phase n d)⁻¹ * p.coeff n)

lemma point_mono (z : B.base) (n : ℕ) :
    ProductSer.point B integers z (p.mono B d n) = p.coeff n * physical d (z.val 0)^n := by
  rw [mono,ProductSer.point_term,liftPower,Fin.prod_univ_one,physical_power]
  change (phase n d)⁻¹ * p.coeff n * power ((n:ℝ≥0):ℝ) (z.val 0) = _
  rw [NNReal.coe_natCast]
  ring

lemma full_mono (n : ℕ) (α : Exponent 1) :
    ProductSer.full B integers (fun _ ↦ d) α (p.mono B d n) =
      if α = (degree n).val then p.coeff n else 0 := by
  rw [mono,ProductSer.full_term]
  by_cases h : α = (degree n).val
  · subst α
    simp [degree,phases,phase_ne_zero]
  · simp [h]

lemma mono_summable (h : A.L * ((l:ℝ)+1) * Real.exp (-(B.core 0).L)^A.k < 1) :
    Summable (p.mono B d) := by
  let R := Real.exp (-(B.core 0).L)
  have hr : 0 ≤ R := (Real.exp_pos _).le
  have hz : (R:ℂ) ∈ A.disk l := by simpa [Domain.disk,Real.norm_of_nonneg hr] using h
  have hs : Summable (fun n ↦ ‖p.coeff n‖ * R^n) := by
    simpa only [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr] using
      (p.taylor hz).summable.norm
  refine hs.of_norm_bounded fun n ↦ ?_
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro z
  change ‖ProductSer.point B integers z (p.mono B d n)‖ ≤ _
  rw [point_mono,norm_mul,norm_pow,norm_physical]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_le_exp.mpr (neg_le_neg (z.property 0).1.le)) n) (norm_nonneg _)

def pure : ProductSer B integers := ∑' n, p.mono B d n

variable {B} (h : A.L * ((l:ℝ)+1) * Real.exp (-(B.core 0).L)^A.k < 1)

include h in
lemma point_pure (z : B.base) :
    ProductSer.point B integers z (p.pure B d) = p.f (physical d (z.val 0)) := by
  have hi : physical d (z.val 0) ∈ A.disk l := by
    change A.L * ((l:ℝ)+1) * ‖physical d (z.val 0)‖ ^ A.k < 1
    rw [norm_physical]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_le_exp.mpr (neg_le_neg (z.property 0).1.le)) _)
        (mul_nonneg A.Lpos.le (by positivity))) h
  rw [pure,ContinuousLinearMap.map_tsum _ (p.mono_summable B d h)]
  simp_rw [point_mono]
  exact (p.taylor hi).tsum_eq

include h in
lemma full_pure (α : Exponent 1) :
    ProductSer.full B integers (fun _ ↦ d) α (p.pure B d) =
      ∑' n, if α = (degree n).val then p.coeff n else 0 := by
  rw [pure,ContinuousLinearMap.map_tsum _ (p.mono_summable B d h)]
  simp_rw [full_mono]

end Piece
end Dulac.Summability
