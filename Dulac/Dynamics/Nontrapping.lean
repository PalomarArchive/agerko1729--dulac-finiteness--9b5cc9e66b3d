module

public import Dulac.Dynamics.Cone
public import Dulac.Dynamics.Graph

@[expose] public section

/-!
# Excluding small periodic and homoclinic orbits (Lemma 8.9)

Under cone separation the difference of squared coordinate gaps of
two solutions has no positive maximum. Comparing two time translates
of the same solution excludes both closed and homoclinic loops. This
argument also works when the second eigenvalue is zero.
-/

namespace Dulac

open Set Function Filter
open scoped Topology

private def gap (p q : Plane) : ℝ := (p.1 - q.1)^2 - (p.2 - q.2)^2

private theorem gap_pos {p q : Plane} (h : p.2 = q.2) (hn : p ≠ q) :
    0 < gap p q := by
  have h' : p.1 ≠ q.1 := fun he => hn (Prod.ext he h)
  simpa [gap, h] using sq_pos_of_ne_zero (sub_ne_zero.mpr h')

private theorem hasDerivAt_gap {γ η : ℝ → Plane} {p q : Plane} {t : ℝ}
    (hγ : HasDerivAt γ p t) (hη : HasDerivAt η q t) :
    HasDerivAt (fun t => gap (γ t) (η t))
      (2 * ((γ t).1 - (η t).1) * (p.1 - q.1) -
        2 * ((γ t).2 - (η t).2) * (p.2 - q.2)) t := by
  have h := (hγ.sub hη).hasFDerivAt
  simpa [gap] using (h.fst.hasDerivAt.fun_pow 2).fun_sub (h.snd.hasDerivAt.fun_pow 2)

variable {X : Plane → Plane} {U : Set Plane} {γ η : ℝ → Plane}

private theorem ConeSeparation.not_pos_max (h : ConeSeparation X U)
    (hγ : ∀ t, HasDerivAt γ (X (γ t)) t) (hη : ∀ t, HasDerivAt η (X (η t)) t)
    (hU : ∀ t, γ t ∈ U) (hU' : ∀ t, η t ∈ U)
    {t : ℝ} (hm : ∀ s, gap (γ s) (η s) ≤ gap (γ t) (η t)) :
    gap (γ t) (η t) ≤ 0 := by
  by_contra! hp
  have hmax : IsLocalMax (fun s => gap (γ s) (η s)) t := .of_forall hm
  have hz := hmax.hasDerivAt_eq_zero (hasDerivAt_gap (hγ t) (hη t))
  exact h _ (hU t) _ (hU' t) (sub_pos.mp hp) (by linarith)

private theorem not_injective_of_equal_limits {v : ℝ → ℝ} {p : ℝ}
    (hc : Continuous v) (hbot : Tendsto v atBot (𝓝 p)) (htop : Tendsto v atTop (𝓝 p)) :
    ¬Injective v := by
  intro hi
  rcases hc.strictMono_of_inj hi with h | h
  · have h₁ : p ≤ v 0 := le_of_tendsto hbot
      ((eventually_le_atBot 0).mono fun t ht => h.monotone ht)
    have h₂ : v 1 ≤ p := ge_of_tendsto htop
      ((eventually_ge_atTop 1).mono fun t ht => h.monotone ht)
    exact (h zero_lt_one).not_ge (h₂.trans h₁)
  · have h₁ : v 0 ≤ p := ge_of_tendsto hbot
      ((eventually_le_atBot 0).mono fun t ht => h.antitone ht)
    have h₂ : p ≤ v 1 := le_of_tendsto htop
      ((eventually_ge_atTop 1).mono fun t ht => h.antitone ht)
    exact (h zero_lt_one).not_ge (h₁.trans h₂)

theorem ConeSeparation.not_homoclinic (h : ConeSeparation X U)
    (hγ : ∀ t, HasDerivAt γ (X (γ t)) t) (hi : Injective γ) (hU : ∀ t, γ t ∈ U)
    {x : Plane} (hbot : Tendsto γ atBot (𝓝 x)) (htop : Tendsto γ atTop (𝓝 x)) : False := by
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  obtain ⟨a, b, he, hn⟩ := not_injective_iff.mp
    (not_injective_of_equal_limits hc.snd hbot.snd_nhds htop.snd_nhds)
  let g := fun t : ℝ => gap (γ (t + a)) (γ (t + b))
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_gap (solution_shift hγ a t) (solution_shift hγ b t)).continuousAt
  have hp : 0 < g 0 := by simpa [g] using gap_pos he (hi.ne hn)
  have hlim (l : Filter ℝ) (hl : Tendsto γ l (𝓝 x))
      (hs : ∀ c : ℝ, Tendsto (fun t => t + c) l l) : Tendsto g l (𝓝 0) := by
    have ha := hl.comp (hs a)
    have hb := hl.comp (hs b)
    simpa [g, gap] using
      ((ha.fst_nhds.sub hb.fst_nhds).pow 2).sub ((ha.snd_nhds.sub hb.snd_nhds).pow 2)
  have ht : Tendsto g (cocompact ℝ) (𝓝 0) := by
    rw [cocompact_eq_atBot_atTop]
    exact (hlim atBot hbot (fun c => tendsto_atBot_add_const_right _ c tendsto_id)).sup
      (hlim atTop htop (fun c => tendsto_atTop_add_const_right _ c tendsto_id))
  obtain ⟨t, hm⟩ := hg.exists_forall_ge' 0 (ht.eventually_le_const hp)
  have hz : g t ≤ 0 := h.not_pos_max (solution_shift hγ a) (solution_shift hγ b)
    (fun u => hU (u + a)) (fun u => hU (u + b)) hm
  exact hp.not_ge ((hm 0).trans hz)

/-- Formulation independent of uniqueness in the target chart. -/
theorem ConeSeparation.not_simple_periodic (h : ConeSeparation X U)
    (hγ : ∀ t, HasDerivAt γ (X (γ t)) t) (hU : ∀ t, γ t ∈ U)
    {T : ℝ} (hT : 0 < T) (hp : Periodic γ T) (hi : ∀ t, γ (t + T / 2) ≠ γ t) :
    False := by
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  obtain ⟨a, ha⟩ := equal_half_shift hc.snd (hp.comp Prod.snd)
  let g := fun t : ℝ => gap (γ (t + T / 2)) (γ t)
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_gap (solution_shift hγ (T / 2) t) (hγ t)).continuousAt
  have hpos : 0 < g a := gap_pos ha (hi a)
  have hgp : Periodic g T := fun t => by simp only [g, add_right_comm t T, hp (t + T / 2), hp t]
  obtain ⟨_, ⟨t, rfl⟩, hm⟩ := (hgp.compact_of_continuous hT.ne' hg).exists_isMaxOn
    (range_nonempty g) continuous_id.continuousOn
  have hmax (s : ℝ) : g s ≤ g t := hm (mem_range_self s)
  have hz : g t ≤ 0 := h.not_pos_max (solution_shift hγ (T / 2)) hγ
    (fun u => hU (u + T / 2)) hU hmax
  exact hpos.not_ge ((hmax a).trans hz)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : E → E} {G C : Set E} {p : E}

/-- Local coordinates on the phase set send velocities to a planar
field with cone separation. We only require injectivity on that set. -/
def HasConeChart (Y : E → E) (C : Set E) (p : E) : Prop :=
  ∃ N ∈ 𝓝 p, ∃ (f : E → Plane) (X : Plane → Plane),
    ContinuousAt f p ∧ InjOn f (C ∩ N) ∧
    (∀ x ∈ C ∩ N, ∃ L : E →L[ℝ] Plane, HasFDerivAt f L x ∧ L (Y x) = X (f x)) ∧
    ConeSeparation X (f '' (C ∩ N))

/-- A diagonal linear part in suitable local coordinates supplies
the uniform cone estimate. -/
theorem hasConeChart_of_diagonal {N : Set E} (hN : N ∈ 𝓝 p) {f : E → Plane}
    (hc : ContinuousAt f p) (hi : InjOn f (C ∩ N))
    (hd : ∀ x ∈ C ∩ N, ∃ L : E →L[ℝ] Plane, HasFDerivAt f L x ∧ L (Y x) = X (f x))
    {D : Plane →L[ℝ] Plane} (hX : HasStrictFDerivAt X D (f p))
    {a b : ℝ} (hD : ∀ v, D v = (a * v.1, b * v.2))
    (hab : (0 < a ∧ b < a) ∨ (a < 0 ∧ a < b)) :
    HasConeChart Y C p := by
  obtain ⟨U, hu, he⟩ := exists_coneSeparation hX hD hab
  have hs : C ∩ (N ∩ f ⁻¹' U) ⊆ C ∩ N := fun _ h => ⟨h.1, h.2.1⟩
  refine ⟨N ∩ f ⁻¹' U, inter_mem hN (hc hu), f, X, hc, hi.mono hs,
    fun x hx => hd x (hs hx), ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact he _ hx.2.2 _ hy.2.2

private theorem chart_solution {f : E → Plane}
    (hf : ∀ x ∈ C, ∃ L : E →L[ℝ] Plane, HasFDerivAt f L x ∧ L (Y x) = X (f x))
    {γ : ℝ → E} (hd : ∀ t, HasDerivAt γ (Y (γ t)) t) (hm : ∀ t, γ t ∈ C) (t : ℝ) :
    HasDerivAt (f ∘ γ) (X (f (γ t))) t := by
  obtain ⟨L, hL, he⟩ := hf _ (hm t)
  rw [← he]
  exact hL.comp_hasDerivAt t (hd t)

theorem noSmallLoops_of_coneCharts (hG : G ⊆ C)
    (hc : ∀ x ∈ G, Y x = 0 → HasConeChart Y C x) : NoSmallLoops Y G := by
  intro x hx hz
  obtain ⟨N, hN, f, X, hf, hi, hL, hcone⟩ := hc x hx hz
  refine ⟨N, hN, ?_⟩
  intro γ hd hj hm hbot htop
  have hm' (t : ℝ) : γ t ∈ C ∩ N := ⟨hG (hm t).1, (hm t).2⟩
  have hinj : Injective (f ∘ γ) := fun a b he => hj (hi (hm' a) (hm' b) he)
  exact hcone.not_homoclinic (chart_solution hL hd hm') hinj
    (fun t => mem_image_of_mem _ (hm' t)) (hf.tendsto.comp hbot) (hf.tendsto.comp htop)

/-- No periodic orbit of the field lies wholly in this neighbourhood
within the phase set. -/
theorem HasConeChart.excludes_periodic (hc : HasConeChart Y C p) (hY : LocallyLipschitz Y) :
    ∃ N ∈ 𝓝 p, ∀ s, IsPeriodicOrbit Y s → ¬s ⊆ C ∩ N := by
  obtain ⟨N, hN, f, X, _, hi, hL, hcone⟩ := hc
  refine ⟨N, hN, ?_⟩
  rintro s ⟨γ, hd, hp, hn, rfl⟩ hsub
  have hm (t : ℝ) := hsub (mem_range_self t)
  have hcg : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨T, hT, he⟩ := periods_eq_zmultiples hcg hn hp
  have hper : Periodic γ T := show T ∈ periods γ from he.symm ▸ AddSubgroup.mem_zmultiples T
  refine hcone.not_simple_periodic (chart_solution hL hd hm)
    (fun t => mem_image_of_mem _ (hm t)) hT (hper.comp f) ?_
  intro t h
  have hlt := lt_add_of_pos_right t (half_pos hT)
  have hsame := hi (hm (t + T / 2)) (hm t) h
  exact hlt.ne' (solution_injOn_period hY hd hT he t
    ⟨hlt.le, add_lt_add_right (half_lt_self hT) t⟩ ⟨le_rfl, lt_add_of_pos_right t hT⟩ hsame)

end Dulac
