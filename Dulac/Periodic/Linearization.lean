module

public import Dulac.Periodic.Average
public import Dulac.Periodic.Closing

@[expose] public section

/-! # Linearization by periodic averaging -/

namespace Dulac.Periodic

open Filter Set Function Saddle Saddle.Axis
open scoped Topology

noncomputable section

/-- Restrict the averaged eigenfunction to the real slice. Its
real part has the prescribed differential at the origin, so
it gives the second coordinate of an analytic conjugacy. -/
theorem linearization (ρ : Finite.Rational) {F : Point → Point} {G : Z → Z}
    (_hF : AnalyticAt ℝ F 0) (hX : ∀ᶠ z in 𝓝 0, (F z).1 = z.1)
    (hG : AnalyticAt ℂ G 0) (h₀ : G 0 = 0) (he : ∀ᶠ p in 𝓝 0, G (embed p) = embed (F p))
    (hd : ∀ v, fderiv ℂ G 0 v = (v.1,-(ρ.val : ℂ)*v.2)) (hc : Closes G (period ρ)) :
    ∃ C : Change, ∀ᶠ z in 𝓝 0, C.push F z = (z.1,-ρ.val*z.2) := by
  obtain ⟨f,hf,hz,hd,heq⟩ := eigenfunction ρ hG h₀ hd hc
  let φ (p : Point) := (p.1,(f (embed p)).re)
  have hφ : AnalyticAt ℝ φ 0 := analyticAt_fst.prod
    ((Complex.reCLM.analyticAt _).comp (hf.comp_of_eq (emb.analyticAt 0) emb.map_zero))
  have hzero : φ 0 = 0 := by simp [φ,show embed 0 = 0 from emb.map_zero,hz]
  have hder {p : Point} (h : AnalyticAt ℝ f (embed p)) (v : Point) :
      fderiv ℝ φ p v = (v.1,(fderiv ℝ f (embed p) (embed v)).re) := by
    have he := ((hasFDerivAt_id (𝕜 := ℝ) p).fst.prodMk
      (Complex.reCLM.hasFDerivAt.comp _ (h.differentiableAt.hasFDerivAt.comp p emb.hasFDerivAt))).fderiv
    exact congrArg (fun A : Point →L[ℝ] Point => A v) he
  have hid : fderiv ℝ φ 0 = .id ℝ Point := by
    apply ContinuousLinearMap.ext
    intro v
    rw [hder (p := 0) hf,show embed 0 = 0 from emb.map_zero,hd]
    rfl
  let C := Change.ofTangent φ hφ hzero (hid ▸ hφ.differentiableAt.hasFDerivAt)
  have h : ∀ᶠ p in 𝓝 0, fderiv ℝ φ p (F p) = ((φ p).1,-ρ.val*(φ p).2) := by
    filter_upwards [emb0.eventually hf.eventually_analyticAt,emb0.eventually heq,he,hX] with p hp hd he hx
    rw [hder hp,← he,hd,hx]
    simp [φ,Complex.mul_re]
  refine ⟨C,?_⟩
  filter_upwards [C.tendsto_inv.eventually h,C.right] with p hp he
  change φ (C.g p) = p at he
  rwa [he] at hp

end
end Dulac.Periodic

namespace Dulac.Saddle.Finite

open Filter Axis
open scoped Topology

/-- Vanishing of every resonant term implies convergent analytic
linearization. The coordinate changes in the finite blocks need
not converge to each other. -/
theorem Rational.linearize {ρ : Rational} {F : Point → Point}
    (h : ∀ M, Nonempty (Block F ρ.val (fun _ => 0) (ρ.p*(M+1)) (ρ.q*(M+1))))
    (ha : AnalyticAt ℝ F 0) (hx : ∀ᶠ z in 𝓝 0, (F z).1 = z.1) :
    ∃ C : Change, ∀ᶠ z in 𝓝 0, C.push F z = (z.1,-ρ.val*z.2) := by
  obtain ⟨G,hG,h₀,he,hd,hc⟩ := Periodic.complex_period h ha hx
  exact Periodic.linearization ρ ha hx hG h₀ he hd hc

end Dulac.Saddle.Finite
