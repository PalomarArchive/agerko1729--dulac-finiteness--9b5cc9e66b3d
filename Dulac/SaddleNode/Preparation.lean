module

public import Dulac.SaddleNode.Jet
public import Mathlib.Analysis.Analytic.Polynomial

@[expose] public section

/-! # Finite analytic orbital preparation of an isolated saddle-node -/

open Filter Set Function Dulac.Saddle Dulac.Saddle.Axis
open scoped Topology ContDiff

noncomputable section
namespace Dulac.SaddleNode

variable {F : Point → Point} {l : ℝ}

/-- Only the linear term in y is resonant. -/
lemma homological {b : ℝ → ℝ} (hb : AnalyticAt ℝ b 0) {a : ℝ} (hn : a ≠ 0) :
    ∃ (μ : ℝ) (g : ℝ → ℝ), AnalyticAt ℝ g 0 ∧ g 0 = b 0 / a ∧
      ∀ᶠ y in 𝓝 0, b y + a * (y * deriv g y - g y) = μ*y := by
  obtain ⟨v,hv,_,he⟩ := split (show AnalyticAt ℝ (fun t => b t - b 0) 0 from
    hb.sub analyticAt_const) (sub_self _)
  obtain ⟨u,hu,_,hue⟩ := log_primitive hv
  let g := fun t => (b 0 - t * u t) / a
  have ha : AnalyticAt ℝ g 0 := (analyticAt_const.sub (analyticAt_id.mul hu)).div analyticAt_const hn
  refine ⟨v 0,g,ha,by simp [g],?_⟩
  filter_upwards [he,hue,hu.eventually_analyticAt] with y he hu hy
  have hd := ((((hasDerivAt_id y).fun_mul hy.differentiableAt.hasDerivAt).const_sub (b 0)).div_const a).deriv
  change deriv g y = _ at hd
  rw [hd]
  dsimp only [g,id_eq]
  field_simp
  linear_combination he - y * hu

lemma Jet.initial_zero (h : Semi F l) {k : ℕ} (J : Jet F k 0) : J.B 0 = 0 := by
  have H := h.change J.C
  have he : (fun t : ℝ => (J.C.push F (t,0)).2) =ᶠ[𝓝 0]
      (fun t => t * (J.w (t,0)*J.B (t,0))) := by
    filter_upwards [horizontal.eventually J.eqn] with t ht
    rw [ht]
    simp [mul_left_comm]
  have hd : HasDerivAt (fun t : ℝ => (t,(0:ℝ))) (1,0) 0 :=
    (hasDerivAt_id 0).prodMk (hasDerivAt_const _ _)
  have ha := H.analytic.differentiableAt.hasFDerivAt.snd.comp_hasDerivAt
    (f := fun t : ℝ => (t,(0:ℝ))) 0 hd
  have hb := (hasDerivAt_id (0:ℝ)).fun_mul
    ((J.wa.mul J.ba).differentiableAt.hasFDerivAt.comp_hasDerivAt
      (f := fun t : ℝ => (t,(0:ℝ))) 0 hd)
  have hz := ha.unique (hb.congr_of_eventuallyEq he)
  change (fderiv ℝ (J.C.push F) 0 (1,0)).2 = 1 * (J.w 0 * J.B 0) + 0 * _ at hz
  simp only [H.linear,mul_zero,one_mul,zero_mul,add_zero] at hz
  exact (mul_eq_zero.mp hz.symm).resolve_left J.nz

theorem Jet.next (h : Semi F l) {k j : ℕ} (hk : 0 < k) (J : Jet F k j) :
    Nonempty (Jet F k (j+1)) := by
  have hb : AnalyticAt ℝ (fun y => J.B (0,y)) 0 :=
    J.ba.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  obtain ⟨μ,g,hg,hg₀,he⟩ := homological hb J.eigen
  let f (p : Point) := (p.1,p.2 + p.1^(j+1)*g p.2)
  have hu : AnalyticAt ℝ (fun p : Point => g p.2) 0 := hg.comp_of_eq analyticAt_snd rfl
  have hf : AnalyticAt ℝ f 0 := analyticAt_fst.prod (analyticAt_snd.add ((analyticAt_fst.pow _).mul hu))
  have hd {p : Point} (hh : AnalyticAt ℝ g p.2) (v : Point) :
      fderiv ℝ f p v = (v.1,v.2 + (j+1)*p.1^j*v.1*g p.2 + p.1^(j+1)*deriv g p.2*v.2) := by
    have hid := hasFDerivAt_id (𝕜 := ℝ) p
    have hi := (hid.fst.prodMk (hid.snd.add ((hid.fst.pow (j+1)).mul
      (hh.differentiableAt.hasDerivAt.comp_hasFDerivAt p hid.snd)))).fderiv
    have hv := congrArg (fun L : Point →L[ℝ] Point => L v) hi
    simp at hv
    change fderiv ℝ f p v = _ at hv
    rw [hv]
    congr 1
    ring
  have hid : fderiv ℝ f 0 = .id ℝ Point := by
    apply ContinuousLinearMap.ext
    intro v
    rw [hd (p := 0) hg]
    by_cases hj : j = 0
    · subst j
      change g 0 = J.B 0 / _ at hg₀
      simp [hg₀,Jet.initial_zero h J]
    · simp [hj]
  let D := Change.ofTangent _ hf (by simp [f]) (hid ▸ hf.differentiableAt.hasFDerivAt)
  let P := J.P + Polynomial.monomial (j+1) μ
  have hP : P.natDegree ≤ j+1 := (Polynomial.natDegree_add_le _ _).trans
    (max_le (J.deg.trans (Nat.le_succ _)) (Polynomial.natDegree_monomial_le _))
  have h₀ : P.eval 0 ≠ 0 := by simpa [P,Polynomial.eval_monomial] using J.eigen
  let R (p : Point) := J.B p + (j+1)*p.1^k*g p.2 +
    deriv g p.2 * (J.P.eval p.1 * p.2 + p.1^(j+1)*J.B p) - P.eval p.1*g p.2 - μ*p.2
  have hR : AnalyticAt ℝ R 0 := by
    have hp (P : Polynomial ℝ) : AnalyticAt ℝ (fun p : Point => P.eval p.1) 0 :=
      analyticAt_fst.aeval_polynomial P
    have hv := hg.deriv.comp_of_eq (show AnalyticAt ℝ (Prod.snd : Point → ℝ) 0 from analyticAt_snd) rfl
    exact ((((J.ba.add ((analyticAt_const.mul (analyticAt_fst.pow _)).mul hu)).add
      (hv.mul (((hp _).mul analyticAt_snd).add ((analyticAt_fst.pow _).mul J.ba)))).sub
        ((hp _).mul hu)).sub (analyticAt_const.mul analyticAt_snd))
  have hz : ∀ᶠ y in 𝓝 (0:ℝ), R (0,y) = 0 := by
    filter_upwards [he] with y he
    simp [R,P,Polynomial.eval_monomial,hk.ne']
    linear_combination he
  obtain ⟨B,hB,_,hBe⟩ := factor_x hR hz
  refine Jet.transfer J.C D J.w J.wa J.nz P hP h₀ B hB ?_
  filter_upwards [J.eqn,hBe,snd_zero.eventually hg.eventually_analyticAt] with p he hb hp
  rw [he,map_smul]
  congr 1
  change fderiv ℝ f p _ = ((f p).1^_, P.eval (f p).1 * (f p).2 + (f p).1^_*_)
  rw [hd hp]
  unfold R P at hb
  dsimp only [f,P]
  simp only [Polynomial.eval_add,Polynomial.eval_monomial] at hb ⊢
  congr 1
  linear_combination p.1^(j+1) * hb

/-- The multiplier may have either sign. Both the field and all changes of
coordinates are real analytic germs, including at the singularity. -/
theorem Semi.prepared (h : Semi F l) :
    ∃ (C : Change) (k : ℕ) (w : Point → ℝ) (P : Polynomial ℝ) (B : Point → ℝ),
      0 < k ∧ AnalyticAt ℝ w 0 ∧ w 0 ≠ 0 ∧ P.natDegree ≤ k ∧ P.eval 0 ≠ 0 ∧
      AnalyticAt ℝ B 0 ∧ ∀ᶠ p in 𝓝 0,
        C.push F p = w p • (p.1^(k+1), P.eval p.1 * p.2 + p.1^(k+1)*B p) := by
  obtain ⟨k,hk,o,hn⟩ := h.rank
  have all (j : ℕ) : Nonempty (Jet F k j) := by
    induction j with
    | zero => exact Order.jet h o hn
    | succ j ih => exact Jet.next h hk ih.some
  obtain ⟨J⟩ := all k
  exact ⟨J.C,k,J.w,J.P,J.B,hk,J.wa,J.nz,J.deg,J.eigen,J.ba,J.eqn⟩

end Dulac.SaddleNode
