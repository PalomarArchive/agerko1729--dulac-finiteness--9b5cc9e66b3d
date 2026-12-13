module

public import Dulac.Saddle.RationalForm
public import Dulac.Saddle.ResonantLetter
public import Dulac.Saddle.LinearLetter
public import Dulac.Saddle.AnalyticAction
public import Dulac.Dynamics.SaddleWord

@[expose] public section

/-! # Real first exits in all four sectors of one analytic saddle chart -/

noncomputable section
open Filter Set Function Topology
namespace Dulac.Saddle
open Axis
variable {ρ : Finite.Rational}

namespace Resonance

lemma Data.sector (D : Data ρ) (c d : ℝ) (hc : c^2 = 1) (hd : d^2 = 1) :
    ∀ᶠ r in ReturnMap.right, ∃ (P : Problem) (B : Action P), P.ρ = ρ ∧
      ∀ z : Point, ‖z‖ ≤ 1 → B.b z * (P.w z)^P.k = D.error (r • reflectMap c d z) := by
  let a := c^ρ.p * d^ρ.q
  have hn : a ≠ 0 := by
    have hu : c ≠ 0 := by intro he; simp [he] at hc
    have hv : d ≠ 0 := by intro he; simp [he] at hd
    exact mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hv)
  let b := fun w => a^D.k * D.b (a*w)
  let f := fun z => a^D.k * a^(D.k+1) * D.f (reflectMap c d z)
  have hb : AnalyticAt ℝ b 0 := analyticAt_const.mul
    (D.hb.comp_of_eq (analyticAt_const.mul analyticAt_id) (by simp))
  have hb' : b 0 ≠ 0 := by simp [b,hn,D.leading]
  have hf : AnalyticAt ℝ f 0 := analyticAt_const.mul
    (D.hf.comp_of_eq ((reflectMap c d).analyticAt 0) (map_zero _))
  obtain ⟨R,hR,h⟩ := action_of_analytic ρ D.k D.rank b hb hb' f hf
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  obtain ⟨P,B,hρ,hk,hB⟩ := h r hr.1 hr.2
  refine ⟨P,B,hρ,fun z hz => ?_⟩
  have he (z : Point) : Channel.base ρ (reflectMap c d z) = a * Channel.base ρ z := by
    simp only [Channel.base,reflectMap_apply,Finite.term,a,mul_pow]; ring
  have hsc : Channel.base ρ (r • z) = r^(ρ.p+ρ.q) * Channel.base ρ z := term_dilation ..
  rw [hB z hz,hk,show P.w z = Channel.base ρ z from congrArg (fun v => Channel.base v z) hρ,
    ←map_smul]
  unfold Data.error coefficient
  dsimp only [b,f]
  rw [he,hsc]
  simp only [mul_pow]
  ring

end Resonance

theorem powers (ρ : ℝ) : Powers ρ := by
  intro X a b h he U hU
  by_cases hi : Irrational ρ
  · exact powers_of_irrational hi h he hU
  obtain ⟨q,rfl⟩ := Finite.rational_of_pos (he.symm ▸ div_pos h.bpos h.apos) hi
  obtain ⟨A,u,g,hu,hg,hcases,he⟩ := h.rational_form q he
  obtain ⟨R,hR,hC⟩ := A.coordinates q.pos hu hg he hU
  have hall (c d : ℝ) (hc : c^2 = 1) (hd : d^2 = 1) :
      ∀ᶠ r in ReturnMap.right, ∀ C : Coordinates X 0 q.val U,
        (∀ z : Point, ‖z‖ ≤ 2 → C.data.perturb z.1 z.2 = (r*z.1)*(r*z.2)*g (r • z)) →
        (C.reflect c d hc hd).Power := by
    have hf (z : Point) (hz : ‖z‖ ≤ 1) : ‖reflectMap c d z‖ ≤ 2 :=
      (reflect_norm hc hd z).trans_le (hz.trans one_le_two)
    rcases hcases with rfl | ⟨D,rfl⟩
    · exact .of_forall fun r C he => (C.reflect c d hc hd).linear_letter (fun z hz => by
        change (C.data.reflect c d hc hd).perturb _ _ = 0
        rw [Prepared.reflected_perturb]
        simpa using he (reflectMap c d z) (hf z hz))
    filter_upwards [D.sector c d hc hd] with r h C he
    obtain ⟨P,B,hP,hB⟩ := h
    apply B.letter (C.reflect c d hc hd) (congrArg Finite.Rational.val hP.symm)
    intro z hz
    have hp := he _ (hf z hz)
    let v := r • reflectMap c d z
    change C.data.perturb (c*z.1) (d*z.2) = v.1*v.2*D.divided v at hp
    change (z.1,-q.val*z.2*(1+(C.data.reflect c d hc hd).perturb z.1 z.2)) = _
    unfold Resonance.Problem.velocity
    rw [hB z hz,hP,← D.error_eq,Prepared.reflected_perturb,hp]
    congr 1
    ring
  have hp : (1:ℝ)^2 = 1 := by norm_num
  have hn : (-1:ℝ)^2 = 1 := by norm_num
  obtain ⟨r,hr,H₁,H₂,H₃,H₄⟩ :=
    ((show ∀ᶠ r in ReturnMap.right, r ∈ Ioo 0 R from Ioo_mem_nhdsGT hR).and
      ((hall _ _ hp hp).and ((hall _ _ hp hn).and ((hall _ _ hn hp).and (hall _ _ hn hn))))).exists
  obtain ⟨C,_,he⟩ := hC r hr.1 hr.2
  refine ⟨C,fun c d hc hd => ?_⟩
  rcases sq_eq_one_iff.mp hc with rfl | rfl <;>
    rcases sq_eq_one_iff.mp hd with rfl | rfl
  · exact H₁ C he
  · exact H₂ C he
  · exact H₃ C he
  · exact H₄ C he

end Dulac.Saddle
