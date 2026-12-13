module

public import Dulac.Saddle.Normalization
public import Dulac.Saddle.Rescaling
public import Dulac.Saddle.Trajectory

@[expose] public section

/-! # Adapted coordinates on a full saddle passage rectangle -/

noncomputable section

open Set Filter Topology

namespace Dulac.Saddle
open Axis

/-- The normalized field also makes sense for a rational ratio. -/
def Prepared.model (d : Prepared) (ρ : ℝ) (z : Point) : Point :=
  (z.1,-ρ*z.2*(1+d.perturb z.1 z.2))

/-- The analytic coordinates map the closed square of radius two into
the requested neighborhood. The vector-field identity is in the
direction needed to pull back solutions. -/
structure Coordinates (X : Point → Point) (o : Point) (ρ : ℝ) (U : Set Point) where
  lift : Point → Point
  coord : Point → Point
  speed : Point → ℝ
  data : Prepared
  ratio_pos : 0 < ρ
  small : ∀ z : Point, ‖z‖ ≤ 2 → |data.perturb z.1 z.2| < 1/2
  origin : lift 0 = o
  left : ∀ᶠ p in 𝓝 o, lift (coord p) = p
  right : ∀ z : Point, ‖z‖ ≤ 2 → coord (lift z) = z
  mem : ∀ z : Point, ‖z‖ ≤ 2 → lift z ∈ U
  analytic : ∀ z : Point, ‖z‖ ≤ 2 →
    AnalyticAt ℝ lift z ∧ AnalyticAt ℝ coord (lift z) ∧ AnalyticAt ℝ speed z
  pos : ∀ z : Point, ‖z‖ ≤ 2 → 0 < speed z
  model : ∀ z : Point, ‖z‖ ≤ 2 → fderiv ℝ lift z (speed z • data.model ρ z) = X (lift z)

lemma small_square {P : Point → Prop} (hp : ∀ᶠ p in 𝓝 (0:Point), P p) :
    ∃ R > 0, ∀ r : ℝ, 0 < r → r < R → ∀ z : Point, ‖z‖ ≤ 2 → P (r • z) := by
  obtain ⟨R,hR,h⟩ := Metric.eventually_nhds_iff.mp hp
  refine ⟨R/2,by positivity,fun r hr hr' z hz ↦ h ?_⟩
  rw [dist_zero_right,norm_smul,Real.norm_of_nonneg hr.le]
  exact (mul_le_mul_of_nonneg_left hz hr.le).trans_lt (by linarith)

/-- Use a given analytic normal form at every sufficiently small scale. -/
theorem Change.coordinates {F : Point → Point} (A : Change)
    {ρ : ℝ} (hρ : 0 < ρ) {u g : Point → ℝ} (hu : AnalyticAt ℝ u 0) (hg : AnalyticAt ℝ g 0)
    (he : ∀ᶠ p in 𝓝 (0:Point), 0 < u p ∧
      A.push F p = u p • (p.1,-ρ*p.2*(1+p.1*p.2*g p)))
    {U : Set Point} (hU : U ∈ 𝓝 0) :
    ∃ R > 0, ∀ r : ℝ, 0 < r → r < R → ∃ C : Coordinates F 0 ρ U,
      HasFDerivAt C.lift (r • ContinuousLinearMap.id ℝ Point) 0 ∧
      ∀ z : Point, ‖z‖ ≤ 2 → C.data.perturb z.1 z.2 = (r*z.1)*(r*z.2)*g (r • z) := by
  obtain ⟨R,hR,hdata⟩ := rescale hg
  have he' : ∀ᶠ p in 𝓝 (0:Point), A.f (A.g p) = p ∧ A.g p ∈ U ∧
      AnalyticAt ℝ A.g p ∧ AnalyticAt ℝ A.f (A.g p) ∧ AnalyticAt ℝ u p ∧ 0 < u p ∧
      fderiv ℝ A.g p (u p • (p.1,-ρ*p.2*(1+p.1*p.2*g p))) = F (A.g p) := by
    filter_upwards [A.right,A.tendsto_inv.eventually hU,A.analytic_inv.eventually_analyticAt,
      A.tendsto_inv.eventually A.analytic.eventually_analyticAt,hu.eventually_analyticAt,he,
      A.unpush_eq F] with p hr hm ha hb hc hd hf
    exact ⟨hr,hm,ha,hb,hc,hd.1,by rw [←hd.2,hf]⟩
  have hpert : ∀ᶠ p in 𝓝 (0:Point), |p.1*p.2*g p| < 1/2 :=
    ((continuousAt_fst.mul continuousAt_snd).mul hg.continuousAt).abs.eventually_lt
      continuousAt_const (by norm_num)
  obtain ⟨S,hS,hh⟩ := small_square (he'.and hpert)
  refine ⟨min R S,lt_min hR hS,?_⟩
  intro r hr hr'
  obtain ⟨d,_,hd⟩ := hdata r hr (hr'.trans_le (min_le_left _ _))
  have H' := hh r hr (hr'.trans_le (min_le_right _ _))
  have H := fun z hz ↦ (H' z hz).1
  let L : Point →L[ℝ] Point := r • ContinuousLinearMap.id ℝ Point
  let M : Point →L[ℝ] Point := r⁻¹ • ContinuousLinearMap.id ℝ Point
  have hLM (z : Point) : L (M z) = z := by simp [L,M,smul_smul,hr.ne']
  have hML (z : Point) : M (L z) = z := by simp [L,M,smul_smul,hr.ne']
  have ha (z : Point) (hz : ‖z‖ ≤ 2) : AnalyticAt ℝ A.g (L z) := (H z hz).2.2.1
  have hder (z : Point) (hz : ‖z‖ ≤ 2) :
      HasFDerivAt (A.g ∘ L) (fderiv ℝ A.g (L z) ∘L L) z :=
    (ha z hz).differentiableAt.hasFDerivAt.comp z L.hasFDerivAt
  let C : Coordinates F 0 ρ U := {
    data := d, lift := A.g ∘ L, coord := M ∘ A.f, speed := u ∘ L
    ratio_pos := hρ
    small := by intro z hz; rw [hd z hz]; exact (H' z hz).2
    origin := by simp [A.zero_inv]
    left := by filter_upwards [A.left] with p hp; simp only [Function.comp_apply,hLM,hp]
    right := fun z hz ↦ by
      have hi : A.f (A.g (L z)) = L z := (H z hz).1
      simp only [Function.comp_apply,hi,hML]
    mem := fun z hz ↦ (H z hz).2.1
    analytic := fun z hz ↦ by
      obtain ⟨_,_,_,hf,hu',_⟩ := H z hz
      exact ⟨(ha z hz).comp (L.analyticAt z),(M.analyticAt _).comp hf,
        hu'.comp_of_eq (L.analyticAt z) rfl⟩
    pos := fun z hz ↦ (H z hz).2.2.2.2.2.1
    model := fun z hz ↦ by
      have hi : L (d.model ρ z) =
          ((L z).1,-ρ*(L z).2*(1+(L z).1*(L z).2*g (L z))) := by
        change (r*z.1,r*(-ρ*z.2*(1+d.perturb z.1 z.2))) =
          (r*z.1,-ρ*(r*z.2)*(1+(r*z.1)*(r*z.2)*g (r • z)))
        rw [hd z hz]
        congr 1
        ring
      rw [(hder z hz).fderiv,ContinuousLinearMap.comp_apply,map_smul L,hi]
      exact (H z hz).2.2.2.2.2.2 }
  refine ⟨C,?_,hd⟩
  have h0 := hder 0 (by simp)
  rw [map_zero,A.hd_inv.fderiv,ContinuousLinearMap.id_comp] at h0
  exact h0

/-- The scale can be chosen arbitrarily small. -/
theorem Diagonal.coordinates {F : Point → Point} {a b : ℝ} (h : Diagonal F a b)
    {ρ : ℝ} (hρ : ρ = b/a) {U : Set Point} (hU : U ∈ 𝓝 0) :
    ∃ R > 0, ∀ r : ℝ, 0 < r → r < R → ∃ C : Coordinates F 0 ρ U,
      HasFDerivAt C.lift (r • ContinuousLinearMap.id ℝ Point) 0 := by
  subst ρ
  obtain ⟨A,u,g,hu,_,hg,he⟩ := h.prepare
  obtain ⟨R,hR,H⟩ := A.coordinates (div_pos h.bpos h.apos) hu hg he hU
  refine ⟨R,hR,fun r hr hs ↦ ?_⟩
  obtain ⟨C,hC,_⟩ := H r hr hs
  exact ⟨C,hC⟩

end Dulac.Saddle
