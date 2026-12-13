module

public import Dulac.Saddle.Modes
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Time integration of a saddle mode

A Taylor index has both travelling counts strictly positive. Once it
has been multiplied into a mode, its frequency cannot vanish. The
primitive is a two-term difference, with no logarithmic factor.
-/

noncomputable section

open Set Dulac.Recovery
open scoped Interval

namespace Dulac.Saddle

variable {d : Core}

def clamp : ℝ → Time := Set.projIcc 0 1 zero_le_one

@[simp] lemma clamp_eq (u : Time) : clamp u.val = u := by
  simp [clamp,Set.projIcc_of_mem _ u.property]

def curve (v : Functions d) (T : d.domain) (u : ℝ) : ℂ := v (clamp u,T)

lemma continuous_curve (v : Functions d) (T : d.domain) : Continuous (curve v T) :=
  v.continuous.comp (continuous_projIcc.prodMk continuous_const)

def primitive (v : Functions d) (z : Box d) : ℂ :=
  ∫ u in 0..z.1.val, curve v z.2 u

lemma continuous_primitive (v : Functions d) : Continuous (primitive v) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun z : Box d ↦ curve v z.2) _ (continuous_subtype_val.comp continuous_fst)
  exact v.continuous.comp ((continuous_projIcc.comp continuous_snd).prodMk
    (continuous_snd.comp continuous_fst))

lemma norm_primitive (v : Functions d) (z : Box d) : ‖primitive v z‖ ≤ ‖v‖ := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun u _ ↦ v.norm_coe_le_norm (clamp u,z.2))).trans ?_
  rw [sub_zero,abs_of_nonneg z.1.property.1]
  exact mul_le_of_le_one_right (norm_nonneg _) z.1.property.2

def integrateLinear (d : Core) : Functions d →ₗ[ℝ] Functions d where
  toFun v := BoundedContinuousFunction.ofNormedAddCommGroup
    (primitive v) (continuous_primitive v) ‖v‖ (norm_primitive v)
  map_add' v w := by
    ext z
    exact intervalIntegral.integral_add ((continuous_curve v z.2).intervalIntegrable _ _)
      ((continuous_curve w z.2).intervalIntegrable _ _)
  map_smul' c v := by
    ext z
    exact intervalIntegral.integral_smul c (curve v z.2)

def integrate (d : Core) : Functions d →L[ℝ] Functions d :=
  (integrateLinear d).mkContinuous 1 fun v ↦ by
    rw [one_mul]
    exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr (norm_primitive v)

lemma integrate_apply (v : Functions d) (z : Box d) :
    integrate d v z = ∫ u in 0..z.1.val, curve v z.2 u := rfl

lemma norm_integrate (v : Functions d) : ‖integrate d v‖ ≤ ‖v‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr (norm_primitive v)

lemma Mode.deriv (a : Mode) (ρ : Ratio) (z : ℂ) (u : ℝ) :
    HasDerivAt (fun u ↦ a.value ρ u z) (a.value ρ u z * ((a.i - ρ.val*a.j:ℝ):ℂ) * z) u := by
  have h : HasDerivAt (fun u ↦ a.exponent ρ u) (ρ.val*a.j-a.i) u := by
    unfold Mode.exponent
    convert ((((hasDerivAt_id u).const_sub 1).mul_const (a.i:ℝ)).add
      ((hasDerivAt_id u).mul_const (ρ.val*a.j))).add_const (a.k:ℝ) using 1 <;> first | rfl | ring
  have he := (h.ofReal_comp.neg.mul_const z).cexp
  rw [show ((a.i - ρ.val*a.j:ℝ):ℂ) = -((ρ.val*a.j-a.i:ℝ):ℂ) by push_cast; ring,mul_assoc]
  exact he

/-- Taylor labels start at `(1,1)` after preparation. -/
abbrev Index := ℕ × ℕ

def indexMode (i : Index) : Mode := ⟨i.1+1,i.2+1,0⟩

lemma index_le (ρ : Ratio) (i : Index) (u : Time) : ρ.lower ≤ (indexMode i).exponent ρ u := by
  have h₁ : ρ.lower ≤ (i.1+1:ℕ) := (min_le_left _ _).trans (by simp)
  have h₂ : ρ.lower ≤ ρ.val * (i.2+1:ℕ) := (min_le_right _ _).trans
    (le_mul_of_one_le_right ρ.pos.le (by simp))
  have h := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr u.property.2)
  have h' := mul_le_mul_of_nonneg_left h₂ u.property.1
  simp only [Mode.exponent,indexMode,Nat.cast_zero,add_zero]
  linarith

/-- The sharp small parameter from (5.9), including the prefactor. -/
def size (ρ : Ratio) (d : Core) := ρ.val * (Real.exp (-ρ.lower*d.L) * d.L)

lemma size_pos (ρ : Ratio) (d : Core) : 0 < size ρ d :=
  mul_pos ρ.pos (mul_pos (Real.exp_pos _) d.Lpos)

/-- A Taylor-mode factor in the right-hand side of the differential equation. -/
def kernel (ρ : Ratio) (i : Index) (z : Box d) : ℂ :=
  -(ρ.val:ℂ) * z.2.val * (indexMode i).value ρ z.1.val z.2.val

lemma norm_kernel (ρ : Ratio) (hd : 1 ≤ d.κ * ρ.lower) (i : Index) (z : Box d) :
    ‖kernel ρ i z‖ ≤ size ρ d := by
  have hk := d.power_bound z.2.property ρ.lower_pos.le hd
  rw [Real.rpow_one,Real.rpow_one] at hk
  have h := mul_le_mul_of_nonneg_right (neg_le_neg (index_le ρ i z.1))
    (d.Lpos.trans z.2.property.1).le
  rw [kernel,norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg ρ.pos.le,
    Mode.value,norm_power,size,mul_assoc,mul_comm ‖z.2.val‖]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) (norm_nonneg _)).trans hk) ρ.pos.le

/-- Bounded kernel on the whole time-core product. -/
def factor (ρ : Ratio) (hd : 1 ≤ d.κ * ρ.lower) (i : Index) : Functions d :=
  BoundedContinuousFunction.ofNormedAddCommGroup (kernel ρ i)
    (by unfold kernel Mode.value power Mode.exponent; fun_prop)
    (size ρ d) (norm_kernel ρ hd i)

lemma norm_factor (ρ : Ratio) (hd : 1 ≤ d.κ * ρ.lower) (i : Index) :
    ‖factor ρ hd i‖ ≤ size ρ d :=
  (BoundedContinuousFunction.norm_le (size_pos ρ d).le).mpr (norm_kernel ρ hd i)

/-- Integration of a Taylor factor times an arbitrary exponential mode.
The denominator is used only for this finite-mode identity. -/
lemma integrate_mode (ρ : Ratio) (hi : Irrational ρ.val) (hd : 1 ≤ d.κ * ρ.lower) (i : Index) (a : Mode) :
    integrate d (factor ρ hd i * a.realize ρ d) ∈ modes ρ d := by
  let b := (indexMode i).add a
  let c := Mode.mk 0 0 (b.i + b.k)
  let r : ℝ := (b.i:ℝ) - ρ.val*b.j
  have hpos : b.j ≠ 0 := by simp [b,Mode.add,indexMode]
  have hr : r ≠ 0 := sub_ne_zero.mpr ((hi.mul_natCast hpos).ne_nat _).symm
  let q := -ρ.val / r
  have hq : (q:ℂ)*(r:ℂ) = -(ρ.val:ℂ) := by
    rw [← Complex.ofReal_mul,show q*r = -ρ.val from div_mul_cancel₀ _ hr,Complex.ofReal_neg]
  have he : integrate d (factor ρ hd i * a.realize ρ d) =
      q • (b.realize ρ d - c.realize ρ d) := by
    ext z
    let T := z.2
    let f := fun u ↦ (q:ℂ) * b.value ρ u T.val
    let g := curve (factor ρ hd i * a.realize ρ d) T
    have hder (u : ℝ) (hu : u ∈ uIcc 0 z.1.val) : HasDerivAt f (g u) u := by
      have hu' : u ∈ Time := by
        rw [uIcc_of_le z.1.property.1] at hu
        exact ⟨hu.1,hu.2.trans z.1.property.2⟩
      have hg : g u = (q:ℂ) * (b.value ρ u T.val * (r:ℂ) * T.val) := by
        change -(ρ.val:ℂ) * T.val * (indexMode i).value ρ (clamp u).val T.val *
          a.value ρ (clamp u).val T.val = _
        rw [show (clamp u).val = u by exact congrArg Subtype.val (clamp_eq ⟨u,hu'⟩)]
        rw [← hq,show b = (indexMode i).add a from rfl,Mode.value_add]
        ring
      rw [hg]
      exact (b.deriv ρ T.val u).const_mul (q:ℂ)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((continuous_curve _ T).intervalIntegrable _ _)
    change (∫ u in 0..z.1.val, g u) = (q:ℂ) * (b.value ρ z.1.val T.val - c.value ρ z.1.val T.val)
    rw [h]
    have hc : c.value ρ z.1.val T.val = b.value ρ 0 T.val := by
      simp [Mode.value,Mode.exponent,c]
    rw [hc,mul_sub]
  rw [he]
  exact (modes ρ d).smul_mem _ ((modes ρ d).sub_mem (modes.of_mode _) (modes.of_mode _))

/-- Stability in the supremum norm with no lower bound on small divisors. -/
theorem integrate_mem {ρ : Ratio} (hi : Irrational ρ.val) (hd : 1 ≤ d.κ * ρ.lower) (i : Index)
    {v : Functions d} (hv : v ∈ modes ρ d) :
    integrate d (factor ρ hd i * v) ∈ modes ρ d := by
  refine modes.induction (P := fun v ↦ integrate d (factor ρ hd i * v) ∈ modes ρ d)
    hv (modes.closed.preimage (by fun_prop)) (by simp) ?_ ?_ (integrate_mode ρ hi hd i)
  · intro x y hx hy
    rw [mul_add,map_add]
    exact (modes ρ d).add_mem hx hy
  · intro a x hx
    rw [mul_smul_comm,map_smul]
    exact (modes ρ d).smul_mem a hx

end Dulac.Saddle
