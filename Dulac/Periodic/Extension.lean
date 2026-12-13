module

public import Dulac.Periodic.Monodromy
public import Dulac.Saddle.Taylor

@[expose] public section

/-! # Complexification of real analytic planar germs -/

open Filter Set Function Dulac.Saddle Dulac.Saddle.Axis
open scoped Topology ContDiff

noncomputable section
namespace Dulac.Periodic

open scoped NNReal ENNReal

def emb : Point →L[ℝ] Z := (Complex.ofRealCLM.comp (.fst ℝ ℝ ℝ)).prod
  (Complex.ofRealCLM.comp (.snd ℝ ℝ ℝ))

lemma emb0 : Tendsto embed (𝓝 0) (𝓝 0) := emb.continuous.tendsto 0

namespace Series

variable {n : ℕ}

def proj (s : Finset (Fin n)) (i : Fin n) : Z →L[ℂ] ℂ :=
  if i ∈ s then .fst ℂ ℂ ℂ else .snd ℂ ℂ ℂ

def mono (s : Finset (Fin n)) : ContinuousMultilinearMap ℂ (fun _ : Fin n => Z) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap (proj s)

lemma norm_mono (s : Finset (Fin n)) : ‖mono s‖ ≤ 1 := by
  apply ContinuousMultilinearMap.opNorm_le_bound zero_le_one
  intro v
  change ‖∏ i, proj s i (v i)‖ ≤ _
  rw [norm_prod,one_mul]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  by_cases h : i ∈ s
  · simpa [proj,h] using norm_fst_le (v i)
  · simpa [proj,h] using norm_snd_le (v i)

lemma real_mono (s : Finset (Fin n)) (p : Point) :
    mono s (fun _ => embed p) = Taylor.monomial p (Taylor.index ⟨n,s⟩) := by
  have h (i : Fin n) : proj s i (embed p) = if i ∈ s then (p.1:ℂ) else (p.2:ℂ) := by
    by_cases h : i ∈ s <;> simp [proj,h,embed]
  change (∏ i, proj s i (embed p)) = _
  simp_rw [h]
  have h₁ : Finset.univ.filter (fun i => i ∈ s) = s := by ext; simp
  have h₂ : Finset.univ.filter (fun i => i ∉ s) = sᶜ := by ext; simp
  rw [Finset.prod_ite,h₁,h₂,Finset.prod_const,Finset.prod_const]
  simp only [Taylor.monomial,Taylor.index,Complex.ofReal_mul,Complex.ofReal_pow]

def complex (p : Taylor.Series) : FormalMultilinearSeries ℂ Z ℂ := fun n =>
  ∑ s : Finset (Fin n), (Taylor.expanded p (1,1) ⟨n,s⟩ : ℂ) • mono s

lemma norm_complex (p : Taylor.Series) (n : ℕ) : ‖complex p n‖ ≤ 2^n * ‖p n‖ := by
  have hb (s : Finset (Fin n)) : ‖(Taylor.expanded p (1,1) ⟨n,s⟩ : ℂ)‖ ≤ ‖p n‖ := by
    simpa [Prod.norm_def] using Taylor.expanded_bound p (1,1) ⟨n,s⟩
  unfold complex
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Finset (Fin n), ‖p n‖ := Finset.sum_le_sum (fun s _ => by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (norm_mono s) (norm_nonneg _)).trans (by simpa using hb s))
    _ = _ := by simp [Fintype.card_finset]

lemma real_complex (p : Taylor.Series) (x : Point) (n : ℕ) :
    complex p n (fun _ => embed x) = p n (fun _ => x) := by
  have h := (Taylor.expanded_sum p x n).tsum_eq
  rw [tsum_fintype] at h
  rw [←h,Complex.ofReal_sum]
  simp only [complex,sum_apply,smul_apply,smul_eq_mul,real_mono]
  apply Finset.sum_congr rfl
  intro s _
  rw [Taylor.expanded_monomial p x,Complex.ofReal_mul]

lemma radius {p : Taylor.Series} (hp : 0 < p.radius) : 0 < (complex p).radius := by
  obtain ⟨r,hr,hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp
  have hrp : 0 < r := by exact_mod_cast hr
  have hb : (↑(r/2) : ℝ≥0∞) ≤ (complex p).radius := by
    apply FormalMultilinearSeries.le_radius_of_summable
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (p.summable_norm_mul_pow hr')
    intro n
    calc
      _ ≤ (2^n * ‖p n‖) * ((r:ℝ)/2)^n :=
        mul_le_mul_of_nonneg_right (norm_complex p n) (by positivity)
      _ = ‖p n‖ * (r:ℝ)^n := by rw [mul_comm (2^n),mul_assoc,←mul_pow]; congr 2; ring
  exact lt_of_lt_of_le (by positivity) hb

end Series

theorem extend {f : Point → ℝ} (h : AnalyticAt ℝ f 0) :
    ∃ g : Z → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ x in 𝓝 0, g (embed x) = f x := by
  obtain ⟨p,hp⟩ := h
  let q := Series.complex p
  have hq := (q.hasFPowerSeriesOnBall (Series.radius hp.radius_pos)).hasFPowerSeriesAt
  refine ⟨q.sum,hq.analyticAt,?_⟩
  filter_upwards [hp.eventually_hasSum,emb0.eventually hq.eventually_hasSum] with x hx hy
  simp only [zero_add] at hx hy
  apply hy.unique
  simpa only [q,Series.real_complex,Complex.ofRealCLM_apply,comp_apply] using Complex.ofRealCLM.hasSum hx

end Dulac.Periodic
