module

public import Dulac.Saddle.AdaptedPassage
public import Dulac.Saddle.ResonantIntegral
public import Dulac.Saddle.ResonantSections

@[expose] public section

/-! # The resonant first integral on an entire real passage -/

noncomputable section

open Filter Topology Set

namespace Dulac.Saddle
open Axis

lemma Coordinates.prepared_arc {X : Point → Point} {o : Point} {U : Set Point} {ρ : Ratio}
    (C : Coordinates X o ρ.val U) {s y : ℝ} (h : C.data.passageRelation ρ s y) :
    ∃ T > 0, ∃ γ : ℝ → Point, γ 0 = (s,1) ∧ γ T = (1,y) ∧ ContinuousOn γ (Icc 0 T) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt γ (C.data.model ρ.val (γ t)) t) ∧
      ∀ t ∈ Icc 0 T, ‖γ t‖ ≤ 1 ∧ 0 < (γ t).1 ∧ 0 < (γ t).2 := by
  obtain ⟨T,hT,rfl,γ,h₀,h₁,hd,_⟩ := h
  have hc : ContinuousOn γ (Icc 0 T) := fun t ht ↦ (hd t ht).1.continuousWithinAt
  have hm : StrictAntiOn (fun t ↦ (γ t).2) (Icc 0 T) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 T) hc.snd
    intro t ht
    obtain ⟨hγ,hx,hx',hy,hy'⟩ := hd t (interior_subset ht)
    have hh : HasDerivAt (fun t ↦ (γ t).2) (C.data.field ρ (γ t)).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
        (hγ.hasDerivAt (mem_interior_iff_mem_nhds.mp ht))
    have hb : ‖γ t‖ ≤ 2 := by
      rw [Prod.norm_def,Real.norm_of_nonneg hx.le,Real.norm_of_nonneg hy.le,max_le_iff]
      constructor <;> linarith [C.data.small]
    have hp := (abs_lt.mp (C.small _ hb)).1
    rw [hh.deriv]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos ρ.pos) hy) (by linarith)
  refine ⟨T,hT,γ,h₀,h₁,hc,fun t ht ↦
    (hd t (Ioo_subset_Icc_self ht)).1.hasDerivAt (Icc_mem_nhds ht.1 ht.2),?_⟩
  intro t ht
  obtain ⟨_,hx,hx',hy,_⟩ := hd t ht
  refine ⟨?_,hx,hy⟩
  rw [Prod.norm_def,Real.norm_of_nonneg hx.le,Real.norm_of_nonneg hy.le]
  have hy' : (γ t).2 ≤ (γ 0).2 := hm.antitoneOn ⟨le_rfl,hT.le⟩ ht ht.1
  rw [h₀] at hy'
  exact max_le hx' hy'

namespace Resonance
variable {P : Problem} (B : Action P) (S : Solver P)

/-- At a nonzero resonance, the base monomial cannot attain a larger
value in the interior than at either of the gates. -/
lemma Action.base_bound {γ : ℝ → Point} {T : ℝ} (hT : 0 ≤ T) (hc : ContinuousOn γ (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt γ (P.velocity (B.b (γ t)) (γ t)) t)
    (he : ∀ t ∈ Icc 0 T, ‖γ t‖ ≤ 1 ∧ 0 < P.w (γ t)) :
    ∀ t ∈ Icc 0 T, P.w (γ t) ≤ max (P.w (γ 0)) (P.w (γ T)) := by
  have hw : ContinuousOn (P.w ∘ γ) (Icc 0 T) := fun t ht ↦
    (Finite.analytic_term _ _ _).continuousAt.comp_continuousWithinAt (hc t ht)
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hw
  intro u hu
  have hh : P.w (γ u) ≤ P.w (γ t) := hm hu
  rcases ht.1.eq_or_lt with rfl | hp
  · exact hh.trans (le_max_left _ _)
  rcases ht.2.eq_or_lt with rfl | hr
  · exact hh.trans (le_max_right _ _)
  have hloc : IsLocalMax (P.w ∘ γ) t :=
    eventually_of_mem (Icc_mem_nhds hp hr) fun _ hx ↦ hm hx
  have hz := hloc.hasDerivAt_eq_zero (along_base (hd t ⟨hp,hr⟩))
  have hb : B.b (γ t) ≠ 0 := by
    intro h
    apply P.leading
    rw [B.couple (γ t) (he t ht).1,h,zero_mul]
  exact (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr P.ρ.qp.ne') hb)
    (pow_ne_zero _ (he t ht).2.ne') hz).elim

theorem Action.gate_identity {X : Point → Point} {o : Point} {U : Set Point}
    (C : Coordinates X o P.ρ.val U)
    (hv : ∀ z, ‖z‖ ≤ 1 → C.data.model P.ρ.val z = P.velocity (B.b z) z)
    {f : ℝ → ℝ} (hf : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hp : ∀ᶠ s in 𝓝[>] 0, C.data.passageRelation ⟨P.ρ.val,P.ρ.pos⟩ s (f s)) :
    ∀ᶠ s in 𝓝[>] 0,
      (Real.log s + B.singular (s^P.ρ.p):ℝ) + S.restriction true (fun _ ↦ s) =
        (B.singular ((f s)^P.ρ.q):ℂ) + S.restriction false (fun _ ↦ f s) := by
  obtain ⟨a,ha,had⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp S.A.eventually_real
  have hs := (show Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).pow P.ρ.p
  have hy := hf.pow P.ρ.q
  rw [zero_pow P.ρ.pp.ne'] at hs
  rw [zero_pow P.ρ.qp.ne'] at hy
  filter_upwards [hp,hs.eventually (gt_mem_nhds ha),hy.eventually (gt_mem_nhds ha)] with s hps hs hy
  obtain ⟨T,hT,γ,h₀,h₁,hc,hd,hu⟩ := Coordinates.prepared_arc (ρ := ⟨P.ρ.val,P.ρ.pos⟩) C hps
  have hg (t : ℝ) (ht : t ∈ Ioo 0 T) : HasDerivAt γ (P.velocity (B.b (γ t)) (γ t)) t := by
    rw [←hv _ (hu t (Ioo_subset_Icc_self ht)).1]
    exact hd t ht
  have hw (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < P.w (γ t) :=
    mul_pos (pow_pos (hu t ht).2.1 _) (pow_pos (hu t ht).2.2 _)
  have hb := B.base_bound hT.le hc hg (fun t ht ↦ ⟨(hu t ht).1,hw t ht⟩)
  have h₀' : P.w (γ 0) = s^P.ρ.p := by rw [h₀]; exact P.w_gate true s
  have h₁' : P.w (γ T) = (f s)^P.ρ.q := by rw [h₁]; exact P.w_gate false (f s)
  rw [h₀',h₁'] at hb
  have he := B.conserved S hT.le hc hg (fun t ht ↦
    ⟨(hu t ht).1,had ⟨hw t ht,(hb t ht).trans_lt (max_lt hs hy)⟩,(hu t ht).2.1.ne'⟩)
  rw [Action.integral,Action.integral,h₀',h₁',h₀,h₁,Real.log_one,zero_add] at he
  exact he.symm

end Resonance
end Dulac.Saddle
