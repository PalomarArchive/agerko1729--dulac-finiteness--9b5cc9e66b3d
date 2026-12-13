module

public import Dulac.Saddle.ResonantDerivative
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! # A directional logarithmic first integral for the resonant saddle -/

noncomputable section

open Set Filter Topology Dulac.Summability

namespace Dulac.Saddle.Resonance
open Axis

variable {P : Problem} (S : Solver P)

lemma Solver.continuousOn {D : Set Point} (h : ∀ z ∈ D, ‖z‖ ≤ 1 ∧ (P.w z:ℂ) ∈ S.A.common) :
    ContinuousOn S.value D := by
  refine continuousOn_tsum ?_ S.summable_correction
    (fun i z hz ↦ (S.node i).out_bound z (h z hz).1 (h z hz).2)
  intro i z hz
  have hw : ContinuousAt P.w z := (Finite.analytic_term _ _ z).continuousAt
  have hm : ContinuousAt (S.node i).i.mon z := (Finite.analytic_term _ _ z).continuousAt
  have ha := ((S.node i).correction.diff.differentiableAt
    (S.A.isOpen_common.mem_nhds (h z hz).2)).continuousAt
  exact ((Complex.continuous_ofReal.continuousAt.comp hm).mul
    (ha.comp_of_eq (Complex.continuous_ofReal.continuousAt.comp hw) rfl)).continuousWithinAt

lemma Solver.derivative {γ : ℝ → Point} {b : ℝ → ℝ} {l r M : ℝ}
    (h : ∀ u ∈ Ioo l r, HasDerivAt γ (P.velocity (b u) (γ u)) u ∧
      ‖γ u‖ ≤ 1 ∧ (P.w (γ u):ℂ) ∈ S.A.common ∧
      P.c = b u*(1-P.w (γ u)*evaluate P.coupling (γ u)) ∧
      ‖(P.ρ.q:ℂ)*b u*(P.w (γ u):ℂ)^(P.k+1)‖ ≤ M)
    {u : ℝ} (hu : u ∈ Ioo l r) :
    HasDerivAt (S.value ∘ γ)
      ((P.ρ.q:ℂ)*b u*(P.w (γ u):ℂ)^(P.k+1)*evaluate P.source (γ u)) u := by
  let f (i : Path) := (S.node i).out ∘ γ
  let g (i : Path) (t : ℝ) := (P.ρ.q:ℂ)*b t*(P.w (γ t):ℂ)^(P.k+1)*(S.node i).residue (γ t)
  have hd (i : Path) (t : ℝ) (ht : t ∈ Ioo l r) : HasDerivAt (f i) (g i t) t := by
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := h t ht
    exact (S.node i).derivative h₁ h₂ h₃ h₄
  have hb (i : Path) (t : ℝ) (ht : t ∈ Ioo l r) : ‖g i t‖ ≤ (M*2)*(S.node i).cost := by
    obtain ⟨_,h₂,h₃,_,h₅⟩ := h t ht
    unfold g
    rw [norm_mul,mul_assoc M]
    exact mul_le_mul h₅ ((S.node i).residue_bound _ h₂ h₃) (norm_nonneg _)
      ((norm_nonneg _).trans h₅)
  obtain ⟨_,h₂,h₃,_⟩ := h u hu
  have he := hasDerivAt_tsum_of_isPreconnected (S.summable.mul_left (M*2)) isOpen_Ioo
    isPreconnected_Ioo hd hb hu (S.summable_out h₂ h₃) hu
  have hs : HasSum (fun i ↦ g i u)
      ((P.ρ.q:ℂ)*b u*(P.w (γ u):ℂ)^(P.k+1)*evaluate P.source (γ u)) :=
    (S.total h₂ h₃).mul_left _
  rw [hs.tsum_eq] at he
  exact he

/-- Regular data left after taking the Laurent part of the reciprocal
saddle coefficient. The identities are on the real passage square. -/
structure Action (P : Problem) where
  b : Point → ℝ
  analytic : ∀ z, ‖z‖ ≤ 1 → AnalyticAt ℝ b z
  a : ℝ → ℝ
  ha : ∀ x, AnalyticAt ℝ a x
  h₀ : a 0 ≠ 0
  μ : ℝ
  couple : ∀ z, ‖z‖ ≤ 1 → P.c = b z*(1-P.w z*evaluate P.coupling z)
  identity : ∀ z, ‖z‖ ≤ 1 → let w := P.w z
    1 + P.ρ.q*b z*(w*deriv a w-P.k*a w + μ*w^P.k + w^(P.k+1)*evaluate P.source z) = 0

namespace Action
variable (B : Action P)

def singular (w : ℝ) := B.a w / w^P.k + B.μ * Real.log w

lemma d_singular {w : ℝ} (hw : w ≠ 0) :
    HasDerivAt B.singular
      ((w*deriv B.a w - P.k*B.a w + B.μ*w^P.k)/w^(P.k+1)) w := by
  have hd := (((B.ha w).differentiableAt.hasDerivAt.div (hasDerivAt_pow P.k w)
    (pow_ne_zero _ hw)).add ((Real.hasDerivAt_log hw).const_mul B.μ))
  have hp : w^(P.k-1)*w = w^P.k := by rw [←pow_succ,Nat.sub_add_cancel P.rank]
  convert hd using 1 <;> try rfl
  rw [pow_succ]
  field_simp
  linear_combination (P.k:ℝ)*B.a w*hp

def integral (z : Point) : ℂ := (Real.log z.1 + B.singular (P.w z):ℝ) + S.value z

/-- The actual first integral has equal values at both ends of any
solution arc staying in the directional domain. -/
theorem conserved {γ : ℝ → Point} {T : ℝ} (hT : 0 ≤ T) (hγ : ContinuousOn γ (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt γ (P.velocity (B.b (γ t)) (γ t)) t)
    (he : ∀ t ∈ Icc 0 T, ‖γ t‖ ≤ 1 ∧ (P.w (γ t):ℂ) ∈ S.A.common ∧ (γ t).1 ≠ 0) :
    B.integral S (γ T) = B.integral S (γ 0) := by
  have hw (t : ℝ) (ht : t ∈ Icc 0 T) : P.w (γ t) ≠ 0 :=
    fun h ↦ S.A.not_zero (he t ht).2.1 (by rw [h,Complex.ofReal_zero])
  have hc : ContinuousOn (P.w ∘ γ) (Icc 0 T) := by
    intro t ht
    exact (Finite.analytic_term _ _ _).continuousAt.comp_continuousWithinAt (hγ t ht)
  have hb : ContinuousOn (B.b ∘ γ) (Icc 0 T) := fun t ht ↦
    (B.analytic _ (he t ht).1).continuousAt.comp_continuousWithinAt (hγ t ht)
  let A (t : ℝ) := (P.ρ.q:ℂ)*B.b (γ t)*(P.w (γ t):ℂ)^(P.k+1)
  have ha : ContinuousOn A (Icc 0 T) :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hb)).mul
      ((Complex.continuous_ofReal.comp_continuousOn hc).pow _)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  have hi : ContinuousOn (B.integral S ∘ γ) (Icc 0 T) := by
    have hs : ContinuousOn (S.value ∘ γ) (Icc 0 T) :=
      (S.continuousOn (D := γ '' Icc 0 T) (by
        rintro _ ⟨t,ht,rfl⟩; exact ⟨(he t ht).1,(he t ht).2.1⟩)).comp hγ (mapsTo_image _ _)
    have hv : ContinuousOn (B.singular ∘ P.w ∘ γ) (Icc 0 T) := fun t ht ↦
      (B.d_singular (hw t ht)).continuousAt.comp_continuousWithinAt (f := P.w ∘ γ) (hc t ht)
    exact (Complex.continuous_ofReal.comp_continuousOn
      ((hγ.fst.log (fun t ht ↦ (he t ht).2.2)).add hv)).add hs
  have hval {t : ℝ} (ht : t ∈ Ioo 0 T) :
      HasDerivAt (S.value ∘ γ) (A t * evaluate P.source (γ t)) t := by
    apply S.derivative (b := B.b ∘ γ) (M := M) _ ht
    intro u hu
    obtain ⟨hn,hc,_⟩ := he u (Ioo_subset_Icc_self hu)
    exact ⟨hd u hu,hn,hc,B.couple _ hn,hM _ (Ioo_subset_Icc_self hu)⟩
  have hder (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt (B.integral S ∘ γ) 0 t := by
    have hu := Ioo_subset_Icc_self ht
    have h₁ : HasDerivAt (fun u ↦ (γ u).1) (γ t).1 t := by
      have hx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hd t ht)
      exact hx
    have h₂ := (B.d_singular (hw t hu)).comp t (h := P.w ∘ γ) (along_base (hd t ht))
    have h₃ := ((h₁.log (he t hu).2.2).add h₂).ofReal_comp.add (hval ht)
    have hj := B.identity (γ t) (he t hu).1
    have hn := pow_ne_zero (P.k+1) (hw t hu)
    convert h₃ using 1 <;> try rfl
    unfold A
    rw [div_self (he t hu).2.2]
    norm_cast
    field_simp
    linear_combination -hj
  have hz := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hi hder
    intervalIntegrable_const
  exact sub_eq_zero.mp (hz.symm.trans (by simp))

end Action
end Dulac.Saddle.Resonance
