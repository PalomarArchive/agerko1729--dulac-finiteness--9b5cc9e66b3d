module

public import Dulac.Saddle.FirstExit

@[expose] public section

/-! # Actual saddle arcs on the two half-axes -/

noncomputable section

open Set Filter Topology

namespace Dulac.Saddle.Coordinates
open Axis

variable {X : Point → Point} {o : Point} {ρ : ℝ} {U : Set Point}
  (C : Coordinates X o ρ U)

lemma factor_pos {z : Point} (hz : ‖z‖ ≤ 2) : 0 < 1+C.data.perturb z.1 z.2 := by
  have := (abs_lt.mp (C.small z hz)).1
  linarith

lemma horizontal_sign {z : Point} (hz : ‖z‖ < 2) (hp : 0 < z.1) :
    0 < (fderiv ℝ C.coord (C.lift z) (X (C.lift z))).1 := by
  rw [C.push hz]
  exact mul_pos (C.pos _ hz.le) hp

lemma vertical_sign {z : Point} (hz : ‖z‖ < 2) (hp : 0 < z.2) :
    (fderiv ℝ C.coord (C.lift z) (X (C.lift z))).2 < 0 := by
  rw [C.push hz]
  exact mul_neg_of_pos_of_neg (C.pos _ hz.le)
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos C.ratio_pos) hp)
      (C.factor_pos hz.le))

/-- Pull back an arbitrary normalized arc and undo the time change. -/
lemma pull_arc {γ : ℝ → Point} {T : ℝ} (hT : 0 < T)
    (h : ∀ t ∈ Icc 0 T, ‖γ t‖ ≤ 2 ∧ HasDerivAt γ (C.data.model ρ (γ t)) t) :
    ∃ S > 0, ∃ k : ℝ ≃o ℝ, k 0 = 0 ∧ k S = T ∧
      ∀ t ∈ Icc 0 S, HasDerivAt (C.lift ∘ γ ∘ k) (X (C.lift (γ (k t)))) t := by
  let a (t : ℝ) := (C.speed (γ t))⁻¹
  have ha : ContinuousOn a (Icc 0 T) := by
    intro t ht
    obtain ⟨hb,hd⟩ := h t ht
    exact (((C.analytic _ hb).2.2.continuousAt.comp hd.continuousAt).inv₀
      (C.pos _ hb).ne').continuousWithinAt
  obtain ⟨S,hS,k,hk₀,hkT,hk⟩ := clock hT ha (fun t ht ↦ inv_pos.mpr (C.pos _ (h t ht).1))
  refine ⟨S,hS,k,hk₀,hkT,?_⟩
  intro t ht
  have hkt : k t ∈ Icc 0 T := ⟨hk₀.symm.trans_le (k.monotone ht.1),(k.monotone ht.2).trans_eq hkT⟩
  obtain ⟨hb,hd⟩ := h _ hkt
  have hdk : HasDerivAt k (C.speed (γ (k t))) t := by simpa [a] using hk t ht
  have he := (C.analytic _ hb).1.differentiableAt.hasFDerivAt.comp_hasDerivAt
    (f := γ ∘ k) t (hd.scomp t hdk)
  rwa [C.model _ hb] at he

/-- Stable half-axis from the entry mark down to an arbitrary positive height. -/
theorem stable_arc {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    ∃ T > 0, ∃ y : ℝ → ℝ, StrictAnti y ∧ y 0 = 1 ∧ y T = u ∧
      ∀ t ∈ Icc 0 T, HasDerivAt (fun s ↦ C.lift (0,y s)) (X (C.lift (0,y t))) t := by
  let b (t : ℝ) := Real.exp (-ρ*t)
  let A := -Real.log u / ρ
  have hA : 0 < A := div_pos (neg_pos.mpr (Real.log_neg hu hu')) C.ratio_pos
  have hm : StrictAnti b := fun _ _ h ↦
    Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left h (neg_neg_of_pos C.ratio_pos))
  have h₀ : b 0 = 1 := by simp [b]
  have h₁ : b A = u := by
    have hi : -ρ*A = Real.log u := by unfold A; field_simp [C.ratio_pos.ne']
    unfold b
    rw [hi,Real.exp_log hu]
  have hd (t : ℝ) (ht : t ∈ Icc 0 A) :
      ‖((0,b t):Point)‖ ≤ 2 ∧ HasDerivAt (fun s ↦ (0,b s)) (C.data.model ρ (0,b t)) t := by
    have hbt : 0 ≤ b t := (Real.exp_pos _).le
    have hbt' := (hm.antitone ht.1).trans_eq h₀
    refine ⟨by rw [Prod.norm_def]; simp [Real.norm_of_nonneg hbt]; linarith,?_⟩
    have h := (hasDerivAt_const t (0:ℝ)).prodMk (((hasDerivAt_id t).const_mul (-ρ)).exp)
    simpa [Prepared.model,Prepared.perturb,b,mul_comm] using h
  obtain ⟨T,hT,k,hk₀,hkT,h⟩ := C.pull_arc (γ := fun t ↦ (0,b t)) hA hd
  exact ⟨T,hT,b ∘ k,hm.comp_strictMono k.strictMono,by simp [hk₀,h₀],by simp [hkT,h₁],h⟩

/-- Unstable half-axis from an arbitrary positive abscissa up to the exit mark. -/
theorem unstable_arc {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    ∃ T > 0, ∃ x : ℝ → ℝ, StrictMono x ∧ x 0 = u ∧ x T = 1 ∧
      ∀ t ∈ Icc 0 T, HasDerivAt (fun s ↦ C.lift (x s,0)) (X (C.lift (x t,0))) t := by
  let b (t : ℝ) := Real.exp (Real.log u+t)
  let A := -Real.log u
  have hA : 0 < A := neg_pos.mpr (Real.log_neg hu hu')
  have hm : StrictMono b := fun _ _ h ↦ Real.exp_lt_exp.mpr (by linarith)
  have h₀ : b 0 = u := by simp [b,Real.exp_log hu]
  have h₁ : b A = 1 := by simp [b,A]
  have hd (t : ℝ) (ht : t ∈ Icc 0 A) :
      ‖((b t,0):Point)‖ ≤ 2 ∧ HasDerivAt (fun s ↦ (b s,0)) (C.data.model ρ (b t,0)) t := by
    have hbt : 0 ≤ b t := (Real.exp_pos _).le
    have hbt' := (hm.monotone ht.2).trans_eq h₁
    refine ⟨by rw [Prod.norm_def]; simp [Real.norm_of_nonneg hbt]; linarith,?_⟩
    have h := (((hasDerivAt_id t).const_add (Real.log u)).exp).prodMk (hasDerivAt_const t (0:ℝ))
    simpa [Prepared.model,b] using h
  obtain ⟨T,hT,k,hk₀,hkT,h⟩ := C.pull_arc (γ := fun t ↦ (b t,0)) hA hd
  exact ⟨T,hT,b ∘ k,hm.comp k.strictMono,by simp [hk₀,h₀],by simp [hkT,h₁],h⟩

end Dulac.Saddle.Coordinates
