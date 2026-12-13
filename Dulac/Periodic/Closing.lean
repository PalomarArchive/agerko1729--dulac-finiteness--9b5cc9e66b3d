module

public import Dulac.Periodic.Estimate

@[expose] public section

/-! # Exact periodicity from finite preparations of unbounded order -/

open Filter Set Function Dulac.Saddle Dulac.Saddle.Axis
open scoped Topology ContDiff

noncomputable section
namespace Dulac.Periodic

lemma vanishing {f : Z → Z} (hf : AnalyticAt ℝ f 0)
    (ho : ∀ n : ℕ, ∃ m, n < m ∧ ∃ C, ∀ᶠ z in 𝓝 0, ‖f z‖ ≤ ‖z.1‖^m*C) :
    f =ᶠ[𝓝 0] 0 := by
  have hline (z : Z) : (fun t : ℝ => f (t • z)) =ᶠ[𝓝 0] 0 := by
    have hg : AnalyticAt ℝ (fun t : ℝ => t • z) 0 := analyticAt_id.smul analyticAt_const
    have ht : Tendsto (fun t : ℝ => t • z) (𝓝 0) (𝓝 0) := by simpa using hg.continuousAt.tendsto
    by_contra he
    obtain ⟨n,g,hg,hg₀,he⟩ :=
      (hf.comp_of_eq hg (zero_smul _ _)).exists_eventuallyEq_pow_smul_nonzero_iff.mpr he
    obtain ⟨m,hm,C,hh⟩ := ho n
    have hpos : ∀ᶠ t in 𝓝 (0:ℝ), t^(m-n) * ‖z.1‖^m * C < ‖g t‖ := by
      apply ContinuousAt.eventually_lt (by fun_prop) hg.continuousAt.norm
      simpa [Nat.sub_ne_zero_of_lt hm] using norm_pos_iff.mpr hg₀
    have hall := (he.and ((ht.eventually hh).and hpos)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))
    obtain ⟨t,ht,he,hb,hp⟩ := (eventually_mem_nhdsWithin.and hall).exists
    change f (t • z) = _ at he
    change ‖f (t • z)‖ ≤ ‖t • z.1‖^m*C at hb
    rw [he,sub_zero,norm_smul,norm_smul,Real.norm_of_nonneg (pow_nonneg ht.le _),
      Real.norm_of_nonneg ht.le,mul_pow] at hb
    have h := mul_lt_mul_of_pos_left hp (pow_pos ht n)
    rw [←mul_assoc,←mul_assoc,←pow_add,Nat.add_sub_of_le hm.le] at h
    exact hb.not_gt h
  have ha : ∀ᶠ z in 𝓝 (0:Z), ∀ t ∈ Icc (0:ℝ) 1, AnalyticAt ℝ f (t • z) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have ht : Tendsto (fun p : Z × ℝ => p.2 • p.1) (𝓝 (0,t)) (𝓝 0) := by
      have h : Continuous (fun p : Z × ℝ => p.2 • p.1) := by fun_prop
      simpa using h.tendsto (0,t)
    exact ht.eventually hf.eventually_analyticAt
  filter_upwards [ha] with z hz
  have hh : AnalyticOnNhd ℝ (fun t : ℝ => f (t • z)) (Icc 0 1) :=
    fun t ht => (hz t ht).comp_of_eq (analyticAt_id.smul analyticAt_const) rfl
  have h := hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Icc
    (by simp : (0:ℝ) ∈ Icc 0 1) (hline z) (by simp : (1:ℝ) ∈ Icc 0 1)
  simpa using h

theorem closes {ρ : Finite.Rational} {G : Z → Z} (h₁ : ∀ z, (G z).1 = z.1)
    (h : ∀ M : ℕ, Nonempty (Approx G ρ.val (ρ.p*(M+1)))) : Closes G (period ρ) := by
  intro ψ hψ hd
  have ha : AnalyticAt ℝ (fun z => ψ (z,period ρ) - z) 0 :=
    ((hψ _ ⟨(period_pos ρ).le,le_rfl⟩).2.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl).sub analyticAt_id
  have he := vanishing ha (fun n =>
    ⟨ρ.p*(n+1),(Nat.lt_succ_self n).trans_le (Nat.le_mul_of_pos_left _ ρ.pp),
      (h n).some.estimate h₁ ψ hψ hd⟩)
  exact he.mono fun _ hz => sub_eq_zero.mp hz

theorem complex_period {ρ : Finite.Rational} {F : Point → Point}
    (h : ∀ M, Nonempty (Finite.Block F ρ.val (fun _ => 0) (ρ.p*(M+1)) (ρ.q*(M+1))))
    (ha : AnalyticAt ℝ F 0) (hx : ∀ᶠ z in 𝓝 0, (F z).1 = z.1) :
    ∃ G : Z → Z, AnalyticAt ℂ G 0 ∧ G 0 = 0 ∧ (∀ᶠ p in 𝓝 0, G (embed p) = embed (F p)) ∧
      (∀ v, fderiv ℂ G 0 v = (v.1,-(ρ.val : ℂ)*v.2)) ∧ Closes G (period ρ) := by
  obtain ⟨f,hf,he⟩ := extend (analyticAt_snd.comp ha)
  let G (z : Z) := (z.1,f z)
  have hG : AnalyticAt ℂ G 0 := analyticAt_fst.prod hf
  have h₁ : ∀ z, (G z).1 = z.1 := fun _ => rfl
  have he : ∀ᶠ x in 𝓝 0, G (embed x) = embed (F x) := by
    filter_upwards [he,hx] with x he hx
    exact Prod.ext (congrArg Complex.ofReal hx.symm) he
  have hs (M : ℕ) := approx (h M).some hx hG he
  obtain ⟨hz,hd⟩ := (hs 1).some.linear (Nat.le_mul_of_pos_left _ ρ.pp) hG h₁
  exact ⟨G,hG,hz,he,hd,closes h₁ hs⟩

end Dulac.Periodic
