module

public import Dulac.Saddle.ResonantEquation

@[expose] public section

/-! # Scaling the Laurent poles and extracting the real logarithm -/

open Filter Set Function Dulac.Algebra Dulac.ReturnMap
open scoped Topology NNReal

noncomputable section
namespace Dulac.Saddle.Resonance

namespace Action

variable {P : Problem} (B : Action P)

lemma rescaled {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    s^(P.ρ.p*P.k) * (B.singular ((s^P.ρ.val*u)^P.ρ.q) - B.singular (s^P.ρ.p)) =
      B.a ((s^P.ρ.val*u)^P.ρ.q) * (u^(P.ρ.q*P.k))⁻¹ - B.a (s^P.ρ.p) +
        s^(P.ρ.p*P.k) * (B.μ * P.ρ.q * Real.log u) := by
  simp only [singular,mul_pow,root_pow P.ρ hs,pow_mul,
    Real.log_mul (pow_ne_zero _ hs.ne') (pow_ne_zero _ hu.ne'),Real.log_pow]
  field_simp
  ring

variable {Vin Vout : X → ℂ} (hin : InChamber Vin) (hout : InChamber Vout)

/-- After division by the leading Laurent pole, the independent parameter
will take the real value s^(pk) log s on the physical graph. -/
theorem regular_equation (hin : InChamber Vin) (hout : InChamber Vout) :
    ∃ (Q : X → ℂ → ℂ) (a : ℂ), InParam Q ∧ a ≠ 0 ∧
      Tendsto (fun x => Q x 0) (orthant 1) (𝓝 0) ∧
      Tendsto (fun x => deriv (Q x) 0) (orthant 1) (𝓝 a) ∧
      ∀ᶠ p in joint 1, p.2.im = 0 →
        let s := p.1 0
        let y := s^P.ρ.val*(1+p.2.re)
        Q p.1 p.2 = (s^(P.ρ.p*P.k):ℝ) *
          ((B.singular (y^P.ρ.q) : ℂ) - B.singular (s^P.ρ.p) + Vout (fun _ => y) - Vin p.1) := by
  let m := P.ρ.p*P.k
  let n := P.ρ.q*P.k
  have hm : 0 < m := Nat.mul_pos P.ρ.pp P.rank
  have hn : 0 < n := Nat.mul_pos P.ρ.qp P.rank
  have ha : AnalyticAt ℝ (fun t : ℝ => B.a (t^P.ρ.q)) 0 :=
    (B.ha _).comp_of_eq (analyticAt_id.pow _) rfl
  obtain ⟨W,hW,he,hd⟩ := shift (chamber_real ha) P.ρ.pos
  have he' : ∀ᶠ x in orthant 1, W x 0 = B.a ((x 0)^P.ρ.p) := by
    have ht : Tendsto (fun x : X => (x,(0:ℂ))) (orthant 1) (joint 1) :=
      tendsto_id.prodMk tendsto_const_nhds
    filter_upwards [ht.eventually he,eventually_pos 1] with x hh hx
    simpa [root_pow P.ρ (hx 0)] using hh rfl
  have h₀ : Tendsto (fun x => W x 0) (orthant 1) (𝓝 (B.a 0:ℂ)) := by
    have h : Tendsto (fun x : X => (x 0)^P.ρ.p) (orthant 1) (𝓝 0) := by
      simpa [P.ρ.pp.ne'] using (tendsto_coord (0:Fin 1)).pow P.ρ.p
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((B.ha 0).continuousAt.tendsto.comp h)).congr' (he'.mono fun _ hh => hh.symm)
  obtain ⟨T,hT,hT',_⟩ := shift hout P.ρ.pos
  let R := fun x z => ((B.μ * P.ρ.q : ℝ):ℂ) * Complex.log (1+z) + T x z - Vin x
  have hR : InParam R := by
    have h : AnalyticAt ℂ (fun z : ℂ => Complex.log (1+z)) 0 :=
      (analyticAt_clog (show (1:ℂ) ∈ Complex.slitPlane from .inl one_pos)).comp_of_eq
        (analyticAt_const.add analyticAt_id) (by simp)
    exact ((InParam.analytic (analyticAt_const.mul h)).add hT).sub (InParam.lift hin)
  obtain ⟨ht,hd⟩ := jet (n := n) hW hR hm h₀ hd
  refine ⟨eqn m n W R,_,eqn_param hW hR _ _,mul_ne_zero
    (Complex.ofReal_ne_zero.mpr B.h₀) (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')),ht,hd,?_⟩
  have hl : ∀ᶠ z : ℂ in 𝓝 0, 0 < 1+z.re :=
    (continuousAt_const.add Complex.continuous_re.continuousAt).eventually_const_lt (by simp)
  filter_upwards [he,hT',tendsto_fst.eventually he',tendsto_fst.eventually (eventually_pos 1),
    tendsto_snd.eventually hl] with p he heT he₀ hp hu hi
  let s := p.1 0
  let u := 1+p.2.re
  let y := s^P.ρ.val*u
  have he₁ : 1+p.2 = (u:ℂ) := by apply Complex.ext <;> simp [u,hi]
  have he₂ : W p.1 p.2 = B.a (y^P.ρ.q) := he hi
  have he₃ : T p.1 p.2 = Vout (fun _ => y) := heT hi
  have h := congrArg Complex.ofReal (B.rescaled (hp 0) hu)
  change (↑(s^m * (B.singular (y^P.ρ.q) - B.singular (s^P.ρ.p))) : ℂ) =
    ↑(B.a (y^P.ρ.q) * (u^n)⁻¹ - B.a (s^P.ρ.p) + s^m * (B.μ * P.ρ.q * Real.log u)) at h
  change eqn m n W R p.1 p.2 = (s^m:ℝ) *
    ((B.singular (y^P.ρ.q):ℂ) - B.singular (s^P.ρ.p) + Vout (fun _ => y) - Vin p.1)
  unfold eqn R
  rw [he₂,he₀,he₃,he₁,←Complex.ofReal_log hu.le]
  push_cast at h ⊢
  linear_combination -h

end Action
end Dulac.Saddle.Resonance
