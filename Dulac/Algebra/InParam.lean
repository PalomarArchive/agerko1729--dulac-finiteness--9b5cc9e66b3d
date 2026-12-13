module

public import Dulac.Algebra.ParamProduct

@[expose] public section

/-!
# Scalar parameter families in a direction chamber

Agreement is required on a product neighbourhood of the origin,
uniformly for the parameter on a direction-dependent disc.
-/

noncomputable section

open Filter Topology Metric
open scoped NNReal

namespace Dulac.Algebra

variable {n : ℕ}

abbrev joint (n : ℕ) := orthant n ×ˢ 𝓝 (0 : ℂ)

theorem joint_radius {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ p in joint n, ‖p.2‖ < ρ :=
  tendsto_snd.eventually (by simpa only [mem_ball_zero_iff] using
    (show ∀ᶠ z : ℂ in 𝓝 0, z ∈ ball 0 ρ from ball_mem_nhds _ hρ))

def InParam (F : Point n → ℂ → ℂ) : Prop :=
  ∃ D : ChamberData n, ∀ d ∈ box n D.ε, ∃ (A : Region n) (r : ℝ) (p : Param A D.grids r),
    D.Matches A ∧ ∀ᶠ x in joint n, p.values d x.1 x.2 = F x.1 x.2

namespace InParam

variable {F H : Point n → ℂ → ℂ}

theorem congr (hF : InParam F) (h : ∀ᶠ x in joint n, F x.1 x.2 = H x.1 x.2) : InParam H := by
  obtain ⟨D, hD⟩ := hF
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨A, r, p, hm, hv⟩ := hD d hd
  exact ⟨A, r, p, hm, (hv.and h).mono fun _ hx => hx.1.trans hx.2⟩

theorem lift {f : Point n → ℂ} (hf : InChamber f) : InParam (fun x _ => f x) := by
  obtain ⟨D, hD⟩ := hf
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨A, r, p, hm, hv⟩ := hD d hd
  refine ⟨A, r, Param.lift p, hm, ?_⟩
  filter_upwards [tendsto_fst.eventually hv] with x hx
  exact (Param.value_lift p _ _).trans hx

theorem analytic {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) : InParam (fun _ : Point n => f) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨ρ, hρ, he⟩ := Metric.eventually_nhds_iff.mp (hasFPowerSeriesAt_iff.mp ha)
  have hh (z : ℂ) (hz : ‖z‖ ≤ ρ / 2) : HasSum (fun l => a.coeff l * z ^ l) (f z) := by
    simpa [smul_eq_mul, mul_comm] using he (show dist z 0 < ρ by
      rw [dist_zero_right]; exact hz.trans_lt (half_lt_self hρ))
  have hn : ‖((ρ / 2 : ℝ) : ℂ)‖ = ρ / 2 := by rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hρ).le]
  have hs := (hh ((ρ / 2 : ℝ) : ℂ) hn.le).summable.norm
  simp only [norm_mul, norm_pow, hn] at hs
  obtain ⟨D, hD⟩ := InChamber.const (n := n) 0
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨A, r, p, hm, _⟩ := hD d hd
  let u := fun k => Family.const D.generated p.wide p.grows (a.coeff k)
  let q : Param A D.grids r := ⟨u, ρ / 2, half_pos hρ, by simpa [u] using hs⟩
  refine ⟨A, r, q, hm, ?_⟩
  filter_upwards [joint_radius (half_pos hρ)] with x hx
  simpa [Param.values, Param.value, q, u] using (hh x.2 hx.le).tsum_eq

theorem common (hF : InParam F) (hH : InParam H) :
    ∃ D : ChamberData n, ∀ d ∈ box n D.ε, ∃ (A : Region n) (r : ℝ) (p q : Param A D.grids r),
      D.Matches A ∧ (∀ᶠ x in joint n, p.values d x.1 x.2 = F x.1 x.2) ∧
        (∀ᶠ x in joint n, q.values d x.1 x.2 = H x.1 x.2) := by
  obtain ⟨D, hf⟩ := hF
  obtain ⟨E, hg⟩ := hH
  choose G hG hD hE using fun i => Recovery.Grid.FG.merge (D.generated i) (E.generated i)
  let W := D.weights ∪ E.weights
  obtain ⟨η, hη, hl, ha⟩ := exists_direction_size W (lt_min D.ε_pos E.ε_pos)
  let J : ChamberData n := ⟨G, hG, W, fun i => max (D.κ i) (E.κ i),
    fun i => (D.κ_pos i).trans_le (le_max_left _ _), η, hη, ha⟩
  refine ⟨J, fun d hd => ?_⟩
  obtain ⟨A, r, p, hA, hp⟩ := hf d (box_mono (hl.trans (min_le_left _ _)) hd)
  obtain ⟨B, s, q, hB, hq⟩ := hg d (box_mono (hl.trans (min_le_right _ _)) hd)
  have hw : Real.pi / 2 < (A.join B).θ := lt_min p.wide q.wide
  have hr : 1 < min r s := lt_min p.grows q.grows
  refine ⟨A.join B, min r s,
    p.restrict (A.join_left B) hw hD hr (min_le_left _ _),
    q.restrict (A.join_right B) hw hE hr (min_le_right _ _), ?_, hp, hq⟩
  exact ⟨congrArg₂ (· ∪ ·) hA.1 hB.1, fun i => congrArg₂ max (hA.2 i) (hB.2 i)⟩

theorem add (hF : InParam F) (hH : InParam H) : InParam (fun x z => F x z + H x z) := by
  obtain ⟨D, hD⟩ := hF.common hH
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨A, r, p, q, hm, hp, hq⟩ := hD d hd
  refine ⟨A, r, p.plus q, hm, ?_⟩
  filter_upwards [hp, hq, tendsto_fst.eventually (A.eventually_common (hm.admissible hd p.wide)),
    joint_radius (p.plus q).pos] with x hx hy hT hz
  exact (p.value_plus q hT hz.le).trans (congrArg₂ (· + ·) hx hy)

theorem mul (hF : InParam F) (hH : InParam H) : InParam (fun x z => F x z * H x z) := by
  obtain ⟨D, hD⟩ := hF.common hH
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨A, r, p, q, hm, hp, hq⟩ := hD d hd
  refine ⟨A, r, p.product q D.generated, hm, ?_⟩
  filter_upwards [hp, hq, tendsto_fst.eventually (A.eventually_common (hm.admissible hd p.wide)),
    joint_radius (p.product q D.generated).pos] with x hx hy hT hz
  exact (p.value_product q D.generated hT hz.le).trans (congrArg₂ (· * ·) hx hy)

theorem neg (hF : InParam F) : InParam (fun x z => -F x z) := by
  simpa using (lift (InChamber.const (-1))).mul hF

theorem sub (hF : InParam F) (hH : InParam H) : InParam (fun x z => F x z - H x z) := by
  simpa only [sub_eq_add_neg] using hF.add hH.neg

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Point n → ℂ → ℂ} (hf : ∀ i ∈ s, InParam (f i)) :
    InParam (fun x z => ∑ i ∈ s, f i x z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (lift (InChamber.const (n := n) 0))
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self _ _)).add (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

end InParam
end Dulac.Algebra
