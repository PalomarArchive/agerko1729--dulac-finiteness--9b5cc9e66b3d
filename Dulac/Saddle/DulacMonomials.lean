module

public import Dulac.Saddle.Normalization

@[expose] public section

/-!
# Rectangular orders in finite Dulac preparation

Both coordinate orders are kept explicitly. The analytic changes
multiply the second coordinate by a unit. Previously retained
monomials respond to this change by a term of higher order in both
coordinates.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Dulac.Saddle.Finite
open Axis

def term (m n : ℕ) (z : Point) := z.1^m*z.2^n

lemma analytic_term (m n : ℕ) (z : Point) : AnalyticAt ℝ (term m n) z :=
  (analyticAt_fst.pow m).mul (analyticAt_snd.pow n)

@[simp] lemma term_x_zero {m : ℕ} (hm : 0 < m) (n : ℕ) (y : ℝ) : term m n (0,y) = 0 := by
  simp [term,hm.ne']

@[simp] lemma term_y_zero (m : ℕ) {n : ℕ} (hn : 0 < n) (x : ℝ) : term m n (x,0) = 0 := by
  simp [term,hn.ne']

def scaleY (u : Point → ℝ) (z : Point) : Point := (z.1,z.2*u z)

lemma term_scale (m n : ℕ) (u : Point → ℝ) (z : Point) :
    term m n (scaleY u z) = term m n z * u z ^ n := by simp [term,scaleY,mul_pow,mul_assoc]

/-- A polynomial with no pure x or pure y powers. -/
inductive Terms : (Point → ℝ) → Prop where
  | zero : Terms (fun _ ↦ 0)
  | cons {P : Point → ℝ} (h : Terms P) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (c : ℝ) :
    Terms (fun z ↦ P z + c * term m n z)

lemma Terms.analytic {P : Point → ℝ} (h : Terms P) : AnalyticAt ℝ P 0 := by
  induction h with
  | zero => exact analyticAt_const
  | cons _ _ _ _ ih => exact ih.add (analyticAt_const.mul (analytic_term _ _ _))

lemma Terms.x_zero {P : Point → ℝ} (h : Terms P) (y : ℝ) : P (0,y) = 0 := by
  induction h with
  | zero => rfl
  | cons _ hm _ _ ih => simp [ih,term_x_zero hm]

lemma Terms.y_zero {P : Point → ℝ} (h : Terms P) (x : ℝ) : P (x,0) = 0 := by
  induction h with
  | zero => rfl
  | cons _ _ hn _ ih => simp [ih,term_y_zero _ hn]

private lemma factor_pow {u g : Point → ℝ} (hu : AnalyticAt ℝ u 0) (hg : AnalyticAt ℝ g 0)
    {s : Point → ℝ} (e : ∀ z, u z = 1+s z*g z) (n : ℕ) :
    ∃ K : Point → ℝ, AnalyticAt ℝ K 0 ∧ ∀ z, u z^n = 1+s z*K z := by
  induction n with
  | zero => exact ⟨fun _ ↦ 0,analyticAt_const,fun z ↦ by simp⟩
  | succ n ih =>
    obtain ⟨K,hK,he⟩ := ih
    refine ⟨fun z ↦ g z + K z * u z,hg.add (hK.mul hu),fun z ↦ ?_⟩
    dsimp only
    rw [pow_succ,he,e]
    ring

lemma Terms.difference {P u g s : Point → ℝ} (h : Terms P) (hu : AnalyticAt ℝ u 0)
    (hg : AnalyticAt ℝ g 0) (e : ∀ z, u z = 1+s z*g z) :
    ∃ K : Point → ℝ, AnalyticAt ℝ K 0 ∧ (∀ y, K (0,y) = 0) ∧ (∀ x, K (x,0) = 0) ∧
      ∀ z, P (scaleY u z) = P z + s z * K z := by
  induction h with
  | zero => exact ⟨fun _ ↦ 0,analyticAt_const,fun _ ↦ rfl,fun _ ↦ rfl,fun z ↦ by simp⟩
  | @cons P h m n hm hn c ih =>
    obtain ⟨K,hK,hx,hy,he⟩ := ih
    obtain ⟨g',hg',he'⟩ := factor_pow hu hg e n
    refine ⟨fun z ↦ K z + c * term m n z * g' z,
      hK.add ((analyticAt_const.mul (analytic_term _ _ _)).mul hg'),
      fun y ↦ by simp [hx,term_x_zero hm],fun x ↦ by simp [hy,term_y_zero _ hn],?_⟩
    intro z
    dsimp only
    rw [he,term_scale,he']
    ring

def velocity (β : Point → ℝ) (z : Point) : Point := (z.1,z.2*β z)

def act (β f : Point → ℝ) (z : Point) := fderiv ℝ f z (velocity β z)

lemma analytic_act {β f : Point → ℝ} (hb : AnalyticAt ℝ β 0) (hf : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (act β f) 0 := by
  have hv : AnalyticAt ℝ (velocity β) 0 := analyticAt_fst.prod (analyticAt_snd.mul hb)
  exact ((hf.fderiv.contDiffAt (n := ω)).clm_apply hv.contDiffAt).analyticAt

lemma act_mul (β : Point → ℝ) {f g : Point → ℝ} {z : Point}
    (hf : AnalyticAt ℝ f z) (hg : AnalyticAt ℝ g z) :
    act β (fun p ↦ f p * g p) z = f z * act β g z + g z * act β f z := by
  unfold act
  rw [fderiv_fun_mul hf.differentiableAt hg.differentiableAt]
  rfl

lemma act_power (β : Point → ℝ) {f : Point → ℝ} {z : Point} {a : ℝ}
    (hf : AnalyticAt ℝ f z) (he : act β f z = a*f z) (m : ℕ) :
    act β (fun z ↦ f z ^ m) z = m*a*f z^m := by
  induction m with
  | zero => simp [act]
  | succ m ih =>
    simp only [pow_succ]
    have ha : AnalyticAt ℝ (fun p ↦ f p^m) z := hf.pow m
    rw [act_mul β ha hf,he,ih,Nat.cast_succ]
    ring

lemma act_term (β : Point → ℝ) (z : Point) (m n : ℕ) :
    act β (term m n) z = (m+n*β z) * term m n z := by
  have hx : act β Prod.fst z = 1*z.1 := by simp [act,velocity,fderiv_fst]
  have hy : act β Prod.snd z = β z*z.2 := by simp [act,velocity,fderiv_snd,mul_comm]
  have h₁ : AnalyticAt ℝ (fun p : Point ↦ p.1^m) z := analyticAt_fst.pow m
  have h₂ : AnalyticAt ℝ (fun p : Point ↦ p.2^n) z := analyticAt_snd.pow n
  unfold term
  rw [act_mul β h₁ h₂,act_power β analyticAt_fst hx m,act_power β analyticAt_snd hy n]
  ring

end Dulac.Saddle.Finite
