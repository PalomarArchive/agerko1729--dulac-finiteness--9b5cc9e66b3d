module

public import Dulac.Saddle.DulacChange

@[expose] public section

/-!
# Advancing a rectangular order

Remove the left edge when `m ≤ ρ n` and the bottom edge otherwise.
The singular equation then has a nonnegative damping coefficient.
In the resonant case only the corner term must be retained.
-/

noncomputable section

open Set Filter Topology

namespace Dulac.Saddle.Finite
open Axis

private lemma solve_edge {γ : ℝ} (hγ : 0 ≤ γ) {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (h₀ : γ = 0 → f 0 = 0) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧
      ∀ᶠ x in 𝓝 0, x * deriv g x + γ * g x = f x := by
  let F (z : Point) := f z.1 - f 0
  have hF : AnalyticAt ℝ F 0 := (hf.comp_of_eq analyticAt_fst rfl).sub analyticAt_const
  obtain ⟨z,_,hz,he⟩ := Briot.solve_axis hγ hF (by simp [F])
  have hh : γ * (f 0 / γ) = f 0 := by
    by_cases h : γ = 0
    · rw [h₀ h,h]; simp
    · field_simp
  refine ⟨fun x ↦ z x + f 0 / γ,hz.add analyticAt_const,?_⟩
  filter_upwards [he] with x hx
  change x * deriv z x + γ * z x = f x - f 0 at hx
  rw [deriv_add_const,mul_add,hh,←add_assoc,hx,sub_add_cancel]

namespace Block

variable {F : Point → Point} {ρ : ℝ} {P : Point → ℝ} {m n : ℕ} (B : Block F ρ P m n)

private def raise {M N : ℕ} (hm : 0 < M) (hn : 0 < N) {g : Point → ℝ} (hg : AnalyticAt ℝ g 0)
    (he : ∀ᶠ z in 𝓝 0, term m n z * B.r z = term M N z * g z) : Block F ρ P M N where
  mp := hm
  np := hn
  terms := B.terms
  C := B.C
  same := B.same
  u := B.u
  r := g
  hu := B.hu
  hr := hg
  pos := B.pos
  eqn := by
    filter_upwards [B.eqn,he] with z hz hh
    rw [hz]
    unfold velocity slope
    rw [hh]

private lemma act_snd {g : ℝ → ℝ} {y : ℝ} (hg : AnalyticAt ℝ g y) :
    act B.β (fun z ↦ g z.2) (0,y) = -ρ*y*deriv g y := by
  have hd := (hg.differentiableAt.hasDerivAt.comp_hasFDerivAt ((0,y):Point)
    (hasFDerivAt_id (𝕜 := ℝ) ((0,y):Point)).snd).fderiv
  change fderiv ℝ (fun z : Point ↦ g z.2) (0,y) = _ at hd
  rw [act,hd]
  change deriv g y * (y * B.β (0,y)) = _
  rw [B.slope_x_zero]
  ring

private lemma act_fst {g : ℝ → ℝ} {x : ℝ} (hg : AnalyticAt ℝ g x) :
    act B.β (fun z ↦ g z.1) (x,0) = x*deriv g x := by
  have hd := (hg.differentiableAt.hasDerivAt.comp_hasFDerivAt ((x,0):Point)
    (hasFDerivAt_id (𝕜 := ℝ) ((x,0):Point)).fst).fderiv
  change fderiv ℝ (fun z : Point ↦ g z.1) (x,0) = _ at hd
  rw [act,hd]
  exact mul_comm _ _

lemma grow_x (hρ : 0 < ρ) (hm : (m:ℝ) ≤ n*ρ) (hz : (m:ℝ) = n*ρ → B.r 0 = 0) :
    Nonempty (Block F ρ P (m+1) n) := by
  let γ := ((n:ℝ)*ρ-m)/ρ
  let f (y : ℝ) := B.r (0,y)/ρ
  have hp : 0 ≤ γ := div_nonneg (sub_nonneg.mpr hm) hρ.le
  have hf : AnalyticAt ℝ f 0 :=
    (B.hr.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).div analyticAt_const hρ.ne'
  have h₀ : γ = 0 → f 0 = 0 := by
    intro h
    have hi : (m:ℝ) = n*ρ := (sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right hρ.ne')).symm
    change B.r 0/ρ = 0
    rw [hz hi,zero_div]
  obtain ⟨g,hg,he⟩ := solve_edge hp hf h₀
  obtain ⟨C,hC⟩ := B.change (show AnalyticAt ℝ (fun z : Point ↦ g z.2) 0
    from hg.comp_of_eq analyticAt_snd rfl)
  have hcy : ∀ᶠ y in 𝓝 (0:ℝ), C.r (0,y) = 0 := by
    filter_upwards [vertical.eventually hC,he,hg.eventually_analyticAt] with y hy hi ha
    rw [hy (Or.inl rfl),B.act_snd ha]
    unfold γ f at hi
    field_simp at hi
    linear_combination -hi
  obtain ⟨u,hu,_,hr⟩ := factor_x C.hr hcy
  refine ⟨C.raise (by omega) B.np hu ?_⟩
  filter_upwards [hr] with z he
  rw [he,term,term,pow_succ]
  ring

include B in
lemma grow_y (hm : (n:ℝ)*ρ < m) : Nonempty (Block F ρ P m (n+1)) := by
  let f (x : ℝ) := -B.r (x,0)
  have hf : AnalyticAt ℝ f 0 :=
    (B.hr.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl).neg
  obtain ⟨g,hg,he⟩ := solve_edge (sub_nonneg.mpr hm.le) hf (by intro hh; linarith)
  obtain ⟨C,hC⟩ := B.change (show AnalyticAt ℝ (fun z : Point ↦ g z.1) 0
    from hg.comp_of_eq analyticAt_fst rfl)
  have hcx : ∀ᶠ x in 𝓝 (0:ℝ), C.r (x,0) = 0 := by
    filter_upwards [horizontal.eventually hC,he,hg.eventually_analyticAt] with x hx hi ha
    rw [hx (Or.inr rfl),B.act_fst ha]
    unfold f at hi
    linear_combination hi
  obtain ⟨u,hu,_,hr⟩ := factor_y C.hr hcx
  refine ⟨C.raise B.mp (by omega) hu ?_⟩
  filter_upwards [hr] with z he
  rw [he,term,term,pow_succ]
  ring

end Block

end Dulac.Saddle.Finite
