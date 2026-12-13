module

public import Dulac.Periodic.Identity

@[expose] public section

/-! # Approximate eigenfunctions from finite rational preparations -/

open Filter Set Function Dulac.Saddle Dulac.Saddle.Axis
open scoped Topology ContDiff

noncomputable section
namespace Dulac.Periodic

variable {F : Point → Point} {G : Z → Z} {ρ : ℝ} {m n : ℕ}

lemma speed {P : Point → ℝ} (B : Finite.Block F ρ P m n) (hX : ∀ᶠ p in 𝓝 0, (F p).1 = p.1) :
    ∀ᶠ p in 𝓝 0, B.u (B.C.f p) = 1 := by
  have hs : (fun p => (B.C.f p).1) =ᶠ[𝓝 0] Prod.fst := B.same.mono fun _ h => h.1
  refine no_axis (B.hu.comp_of_eq B.C.analytic B.C.zero) ?_
  filter_upwards [hs,hs.eventuallyEq_nhds,hX,B.C.analytic.eventually_analyticAt,
    B.C.tendsto.eventually B.eqn,B.C.push_eq F] with p he hd hx ha hv hp hn
  have h : (fderiv ℝ B.C.f p (F p)).1 = p.1 := by
    have hh := ha.differentiableAt.hasFDerivAt.fst.unique
      ((hasFDerivAt_id (𝕜 := ℝ) p).fst.congr_of_eventuallyEq hd)
    exact (congrArg (fun L : Point →L[ℝ] ℝ => L (F p)) hh).trans hx
  rw [hp,hv] at h
  change B.u (B.C.f p) * (B.C.f p).1 = p.1 at h
  rw [he] at h
  exact mul_right_cancel₀ hn (h.trans (one_mul _).symm)

structure Approx (G : Z → Z) (ρ : ℝ) (m : ℕ) where
  g : Z → ℂ
  R : Z → ℂ
  analytic : AnalyticAt ℂ g 0
  regular : AnalyticAt ℂ R 0
  zero : g 0 = 0
  tangent : ∀ v, fderiv ℂ g 0 v = v.2
  eqn : ∀ᶠ z in 𝓝 0, fderiv ℂ g z (G z) = -(ρ:ℂ) * g z + z.1^m * R z

theorem approx (B : Finite.Block F ρ (fun _ => 0) m n) (hX : ∀ᶠ p in 𝓝 0, (F p).1 = p.1)
    (hG : AnalyticAt ℂ G 0) (he : ∀ᶠ p in 𝓝 0, G (embed p) = embed (F p)) :
    Nonempty (Approx G ρ m) := by
  let f := fun p => (B.C.f p).2
  let r := fun p => f p^(n+1) * B.r (B.C.f p)
  have hf : AnalyticAt ℝ f 0 := analyticAt_snd.comp B.C.analytic
  have hr : AnalyticAt ℝ r 0 := (hf.pow _).mul (B.hr.comp_of_eq B.C.analytic B.C.zero)
  obtain ⟨g,hg,heg⟩ := extend hf
  obtain ⟨R,hR,heR⟩ := extend hr
  have hg₀ : g 0 = 0 := (heg.self_of_nhds).trans (by simp [f,B.C.zero])
  refine ⟨⟨g,R,hg,hR,hg₀,deriv_snd hg heg,?_⟩⟩
  have hd : AnalyticAt ℂ (fun z => fderiv ℂ g z (G z)) 0 :=
    ((hg.fderiv.contDiffAt (n := ω)).clm_apply hG.contDiffAt).analyticAt
  apply identity hd ((analyticAt_const.mul hg).add ((analyticAt_fst.pow _).mul hR))
  filter_upwards [he,heg,heR,restrict_deriv hf hg heg,B.C.push_eq F,
    B.C.tendsto.eventually B.eqn,B.same,speed B hX,B.C.analytic.eventually_analyticAt]
    with p he heg heR hd hu hv hs he₁ ha
  have h : fderiv ℝ f p (F p) = -ρ * f p + p.1^m * r p := by
    unfold f
    rw [ha.differentiableAt.hasFDerivAt.snd.fderiv]
    change (fderiv ℝ B.C.f p (F p)).2 = _
    rw [hu,hv,he₁,one_smul]
    unfold Finite.velocity Finite.slope Finite.term r f
    dsimp only
    rw [hs.1]
    ring
  change fderiv ℂ g (embed p) (G (embed p)) =
    -(ρ:ℂ) * g (embed p) + (p.1:ℂ)^m * R (embed p)
  rw [he,hd,h,heg,heR]
  push_cast
  rfl

lemma Approx.linear (A : Approx G ρ m) (hm : 2 ≤ m) (hG : AnalyticAt ℂ G 0)
    (h₁ : ∀ z, (G z).1 = z.1) :
    G 0 = 0 ∧ ∀ v, fderiv ℂ G 0 v = (v.1,-(ρ:ℂ)*v.2) := by
  have h₀ : G 0 = 0 := by
    have h := A.eqn.self_of_nhds
    simp [A.tangent,A.zero,show m ≠ 0 by omega] at h
    exact Prod.ext (h₁ 0) h
  refine ⟨h₀,fun v => Prod.ext ?_ ?_⟩
  · have h := hG.differentiableAt.hasFDerivAt.fst.unique
      ((hasFDerivAt_id (𝕜 := ℂ) (0:Z)).fst.congr_of_eventuallyEq (.of_forall h₁))
    exact congrArg (fun L : Z →L[ℂ] ℂ => L v) h
  · have hj := A.analytic.fderiv.differentiableAt.hasFDerivAt.clm_apply hG.differentiableAt.hasFDerivAt
    have hu := (A.analytic.differentiableAt.hasFDerivAt.const_mul (-(ρ:ℂ))).add
      (((hasFDerivAt_id (𝕜 := ℂ) (0:Z)).fst.pow m).mul A.regular.differentiableAt.hasFDerivAt)
    have he := congrArg (fun L : Z →L[ℂ] ℂ => L v) (hj.unique (hu.congr_of_eventuallyEq A.eqn))
    simpa [h₀,A.tangent,show m ≠ 0 by omega,show m-1 ≠ 0 by omega] using he

end Dulac.Periodic
