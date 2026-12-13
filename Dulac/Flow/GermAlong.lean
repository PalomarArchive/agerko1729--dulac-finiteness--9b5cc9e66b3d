module

/-
Copyright (C) 2026 by Alex Gerko. See docs/FourCycles-LICENSE.txt.
Adapted from FourCycles/GermAlong.lean in the H(2) project.
-/
public import Dulac.Flow.GermFlow
public import Mathlib.Analysis.ODE.ExistUnique

@[expose] public section

/-!
# Analytic dependence along a finite arc

A reference trajectory is required only on the given compact time interval.
Short analytic solutions agree on their overlap by ODE uniqueness, giving a
common time interval for all nearby initial points and parameters.
-/

open Filter Set
open scoped Topology ContDiff

namespace Dulac.GermFlow

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  {F : Data P E → E}

def Solution (F : Data P E → E) (c : P) (z : ℝ → E) (t : ℝ) : Prop :=
  HasDerivAt z (F (c,z t)) t ∧ AnalyticAt ℝ F (c,z t)

namespace Solution
variable {c : P} {a b : ℝ} {f g : ℝ → E}

omit [CompleteSpace P] in
theorem lipschitz {s : Set E} (hc : IsCompact s) (h : ∀ x ∈ s, AnalyticAt ℝ F (c,x)) :
    ∃ K, LipschitzOnWith K (fun x => F (c,x)) s := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
  intro x hx
  have hf : ContDiffAt ℝ 1 (fun y => F (c,y)) x :=
    (h x hx).contDiffAt.comp x (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨k,U,hU,hk⟩ := hf.exists_lipschitzOnWith
  exact ⟨k,U,nhdsWithin_le_nhds hU,hk⟩

omit [CompleteSpace P] in
theorem unique (hf : ∀ t ∈ Icc a b, Solution F c f t)
    (hg : ∀ t ∈ Icc a b, Solution F c g t) (h : f a = g a) :
    EqOn f g (Icc a b) := by
  have cf : ContinuousOn f (Icc a b) := fun t ht => (hf t ht).1.continuousAt.continuousWithinAt
  have cg : ContinuousOn g (Icc a b) := fun t ht => (hg t ht).1.continuousAt.continuousWithinAt
  have hs := (isCompact_Icc.image_of_continuousOn cf).union (isCompact_Icc.image_of_continuousOn cg)
  obtain ⟨K,hK⟩ := lipschitz (F := F) (c := c) hs (by
    rintro x (⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩)
    · exact (hf t ht).2
    exact (hg t ht).2)
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ x => F (c,x))
    (s := fun _ => f '' Icc a b ∪ g '' Icc a b) (fun _ _ => hK) cf
    (fun t ht => (hf t (Ico_subset_Icc_self ht)).1.hasDerivWithinAt)
    (fun t ht => Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩) cg
    (fun t ht => (hg t (Ico_subset_Icc_self ht)).1.hasDerivWithinAt)
    (fun t ht => Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) h

end Solution

private abbrev Family (P E : Type*) := Data P E × ℝ → E

private def Regular (F : Data P E → E) (f : Family P E) (p : Data P E) (t : ℝ) : Prop :=
  AnalyticAt ℝ f (p, t) ∧ Solution F p.1 (fun s => f (p,s)) t

omit [CompleteSpace P] in
private theorem Regular.congr {f g : Family P E} {p : Data P E} {t : ℝ}
    (hf : Regular F f p t) (h : g =ᶠ[𝓝 (p, t)] f) : Regular F g p t := by
  have he : (fun s => g (p, s)) =ᶠ[𝓝 t] (fun s => f (p, s)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto.eventually h
  refine ⟨(hf.1.contDiffAt (n := ω) |>.congr_of_eventuallyEq h).analyticAt, ?_⟩
  change HasDerivAt _ (F (p.1,g (p,t))) t ∧ AnalyticAt ℝ F (p.1,g (p,t))
  rw [h.eq_of_nhds]
  exact ⟨hf.2.1.congr_of_eventuallyEq he,hf.2.2⟩

private def Span (F : Data P E → E) (d : Data P E) (b : ℝ) : Prop :=
  ∃ f : Family P E, ∃ U ∈ 𝓝 d, ∃ δ > (0 : ℝ), ∀ p ∈ U, f (p, 0) = p.2 ∧
    ∀ t ∈ Ioo (-δ) (b + δ), Regular F f p t

private theorem near {d : Data P E} (hF : AnalyticAt ℝ F d) :
    ∃ f : Family P E, ∃ U ∈ 𝓝 d, ∃ δ > (0:ℝ), ∀ p ∈ U, f (p,0) = p.2 ∧
      ∀ t ∈ Ioo (-δ) δ, Regular F f p t := by
  obtain ⟨f,U,hU,δ,hδ,hf⟩ := analytic_local hF
  have he := hf d (mem_of_mem_nhds hU)
  have hg : ContinuousAt (fun q : Data P E × ℝ => (q.1.1,f q)) (d,0) :=
    continuousAt_fst.fst.prodMk ((he.2 _ ⟨neg_neg_of_pos hδ,hδ⟩).1.continuousAt)
  have hv : ∀ᶠ q : Data P E × ℝ in 𝓝 (d,0), AnalyticAt ℝ F (q.1.1,f q) := by
    apply hg.tendsto.eventually
    change ∀ᶠ p in 𝓝 (d.1,f (d,0)), AnalyticAt ℝ F p
    rw [he.1]
    exact hF.eventually_analyticAt
  obtain ⟨ε,hε,hs⟩ := Metric.eventually_nhds_iff.mp hv
  refine ⟨f,U ∩ Metric.ball d ε,inter_mem hU (Metric.ball_mem_nhds d hε),min δ ε,lt_min hδ hε,?_⟩
  intro p hp
  refine ⟨(hf p hp.1).1,?_⟩
  intro t ht
  have hlt := abs_lt.mpr ht
  obtain ⟨h₁,h₂⟩ := (hf p hp.1).2 _ (abs_lt.mp (hlt.trans_le (min_le_left _ _)))
  refine ⟨h₁,h₂,hs (y := (p,t)) ?_⟩
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero]
  exact ⟨hp.2,hlt.trans_le (min_le_right _ _)⟩

private theorem span_zero {d : Data P E} (hF : AnalyticAt ℝ F d) : Span F d 0 := by
  obtain ⟨f,U,hU,δ,hδ,hf⟩ := near hF
  exact ⟨f,U,hU,δ,hδ,by simpa only [zero_add] using hf⟩

private def restart (f : Family P E) (a : ℝ) (p : Data P E) : Data P E := (p.1, f (p, a))
private def tailFlow (f g : Family P E) (a : ℝ) (q : Data P E × ℝ) :=
  g (restart f a q.1, q.2 - a)

omit [CompleteSpace P] in
private theorem restart_smooth {f : Family P E} {p : Data P E} {a : ℝ} (hf : Regular F f p a) :
    ContDiffAt ℝ ω (restart f a) p := by
  have h : ContDiffAt ℝ ω (fun q : Data P E => (q, a)) p := by fun_prop
  exact contDiffAt_fst.prodMk (hf.1.contDiffAt.comp p h)

omit [CompleteSpace P] in
private theorem tail_regular {f g : Family P E} {p : Data P E} {a t : ℝ}
    (hf : Regular F f p a) (hg : Regular F g (restart f a p) (t - a)) :
    Regular F (tailFlow f g a) p t := by
  have h : ContDiffAt ℝ ω (fun q : Data P E × ℝ => (restart f a q.1, q.2 - a)) (p, t) :=
    ((restart_smooth hf).comp (p, t) contDiffAt_fst).prodMk (contDiffAt_snd.sub contDiffAt_const)
  refine ⟨(hg.1.contDiffAt.comp (p, t) h).analyticAt, ?_⟩
  have hd := hg.2.1.scomp t ((hasDerivAt_id t).sub_const a)
  rw [one_smul] at hd
  exact ⟨hd,hg.2.2⟩

omit [CompleteSpace P] in
/-- Extend an analytic family up to the end of a nearby local chart. -/
private theorem span_extend {d : Data P E} {z : ℝ → E} {a b ε : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (he : b < a + ε) (h₀ : z 0 = d.2)
    (hz : ∀ t ∈ Icc 0 a, Solution F d.1 z t)
    (hf : Span F d a) {g : Family P E} {V : Set (Data P E)} (hV : V ∈ 𝓝 (d.1, z a))
    (hg : ∀ p ∈ V, g (p, 0) = p.2 ∧ ∀ t ∈ Ioo (-ε) ε, Regular F g p t) :
    Span F d b := by
  obtain ⟨f, U, hU, η, hη, hf⟩ := hf
  have hd : d ∈ U := mem_of_mem_nhds hU
  have he' : 0 < ε := by linarith
  have ha' : a ∈ Ioo (-η) (a + η) := by constructor <;> linarith
  have hfa : f (d, a) = z a := by
    apply Solution.unique (F := F) (c := d.1) (f := fun t => f (d, t))
      _ hz ((hf d hd).1.trans h₀.symm) ⟨ha, le_rfl⟩
    intro t ht
    exact ((hf d hd).2 t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2
  let W := interior (U ∩ (restart f a) ⁻¹' V)
  have hW : W ∈ 𝓝 d := by
    have hv' : V ∈ 𝓝 (restart f a d) := by simpa only [restart, hfa] using hV
    exact interior_mem_nhds.mpr (inter_mem hU
      ((restart_smooth ((hf d hd).2 a ha')).continuousAt.preimage_mem_nhds hv'))
  have hreg (p : Data P E) (hp : p ∈ W) (t : ℝ) (ht : t ∈ Ioo (a - ε) (a + ε)) :
      Regular F (tailFlow f g a) p t := by
    obtain ⟨hp', hv⟩ := interior_subset hp
    exact tail_regular ((hf p hp').2 a ha')
      ((hg _ hv).2 _ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hagree (p : Data P E) (hp : p ∈ W) (t : ℝ) (hat : a ≤ t)
      (ht : t < a + η) (ht' : t < a + ε) : tailFlow f g a (p, t) = f (p, t) := by
    obtain ⟨hp', hv⟩ := interior_subset hp
    have hstart : tailFlow f g a (p, a) = f (p, a) := by
      simpa only [tailFlow, sub_self, restart] using (hg _ hv).1
    apply Solution.unique (F := F) (c := p.1) (f := fun s => tailFlow f g a (p, s))
      (g := fun s => f (p, s)) _ _ hstart ⟨hat, le_rfl⟩
    · intro s hs
      exact (hreg p hp s ⟨by linarith [hs.1], hs.2.trans_lt ht'⟩).2
    · intro s hs
      exact ((hf p hp').2 s ⟨ha'.1.trans_le hs.1, hs.2.trans_lt ht⟩).2
  let k := fun q : Data P E × ℝ => if q.2 ≤ a then f q else tailFlow f g a q
  let δ := min η (a + ε - b)
  have hδ : 0 < δ := lt_min hη (sub_pos.mpr he)
  refine ⟨k, W, hW, δ, hδ, ?_⟩
  intro p hp
  have hp' : p ∈ U := (interior_subset hp).1
  refine ⟨by simpa only [k, ite_eq_left ha] using (hf p hp').1, ?_⟩
  intro t ht
  have htlo : -η < t := lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ht.1
  have hthi : t < a + ε := by
    have : δ ≤ a + ε - b := min_le_right _ _
    linarith [ht.2]
  by_cases hta : t ≤ a
  · have htη : t < a + η := hta.trans_lt ha'.2
    apply ((hf p hp').2 t ⟨htlo, htη⟩).congr
    filter_upwards [prod_mem_nhds (isOpen_interior.mem_nhds hp)
      (Iio_mem_nhds (lt_min htη hthi))] with q hq
    rcases q with ⟨q, s⟩
    unfold k
    split
    · rfl
    · rename_i hs
      exact hagree q hq.1 s (le_of_not_ge hs) (lt_of_lt_of_le hq.2 (min_le_left _ _))
        (lt_of_lt_of_le hq.2 (min_le_right _ _))
  · apply (hreg p hp t ⟨by linarith, hthi⟩).congr
    filter_upwards [prod_mem_nhds (univ_mem : Set.univ ∈ 𝓝 p) (Ioi_mem_nhds (lt_of_not_ge hta))] with q hq
    exact ite_eq_right (not_le.mpr hq.2)

private theorem span_compact {d : Data P E} {T : ℝ} (hT : 0 ≤ T) {z : ℝ → E}
    (h₀ : z 0 = d.2) (hz : ∀ t ∈ Icc 0 T, Solution F d.1 z t) :
    Span F d T := by
  let A := {t : ℝ | t ∈ Icc 0 T ∧ Span F d t}
  have h0 : 0 ∈ A := ⟨⟨le_rfl, hT⟩, span_zero (by simpa only [h₀,Prod.mk.eta] using (hz 0 ⟨le_rfl,hT⟩).2)⟩
  have hA : A.Nonempty := ⟨0, h0⟩
  have hbound : BddAbove A := ⟨T, fun _ h => h.1.2⟩
  let b := sSup A
  have hb : b ∈ Icc 0 T := ⟨le_csSup hbound h0, csSup_le hA (fun _ h => h.1.2)⟩
  obtain ⟨g, V, hV, ε, he, hg⟩ := near (hz b hb).2
  have hcont : ContinuousAt (fun s => (d.1, z s)) b :=
    continuousAt_const.prodMk (hz b hb).1.continuousAt
  have hnear : ∀ᶠ a in 𝓝 b, V ∈ 𝓝 (d.1, z a) ∧ b - ε / 2 < a := by
    filter_upwards [hcont.preimage_mem_nhds (interior_mem_nhds.mpr hV),
      Ioi_mem_nhds (show b - ε / 2 < b by linarith)] with a ha ha'
    exact ⟨mem_interior_iff_mem_nhds.mp ha, ha'⟩
  obtain ⟨l, u, hbu, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnear
  obtain ⟨a, ha, hla⟩ := exists_lt_of_lt_csSup hA hbu.1
  have hab : a ≤ b := le_csSup hbound ha
  obtain ⟨hVa, hba⟩ := hlu ⟨hla, hab.trans_lt hbu.2⟩
  let c := min T (b + ε / 2)
  have hbc : b ≤ c := le_min hb.2 (by linarith)
  have hc : Span F d c := by
    have hca : c < a + ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    exact span_extend ha.1.1 (hab.trans hbc) hca h₀
      (fun t ht => hz t ⟨ht.1, ht.2.trans ha.1.2⟩) ha.2 hVa hg
  have hcb : c ≤ b := le_csSup hbound (show c ∈ A from ⟨⟨hb.1.trans hbc, min_le_left _ _⟩, hc⟩)
  have hct : c = T := by
    apply min_eq_left
    by_contra! hn
    rw [show c = b + ε / 2 from min_eq_right hn.le] at hcb
    linarith
  exact hct ▸ hc

/-- Jointly analytic dependence on parameters, initial condition
and elapsed time along a given trajectory segment. The open time interval
contains the full closed segment, even for the perturbed fields. -/
theorem analytic_along (c : P) {T : ℝ} (hT : 0 ≤ T) {z : ℝ → E}
    (hz : ∀ t ∈ Icc 0 T, Solution F c z t) :
    ∃ f : Data P E × ℝ → E, ∃ U ∈ 𝓝 (c, z 0), ∃ δ > (0 : ℝ),
      (∀ t ∈ Icc 0 T, f ((c, z 0), t) = z t) ∧
      ∀ p ∈ U, f (p, 0) = p.2 ∧ ∀ t ∈ Ioo (-δ) (T + δ), AnalyticAt ℝ f (p, t) ∧
        Solution F p.1 (fun s => f (p,s)) t := by
  obtain ⟨f, U, hU, δ, hδ, hf⟩ := span_compact (d := (c, z 0)) hT rfl hz
  refine ⟨f, U, hU, δ, hδ, ?_, hf⟩
  have h := hf (c, z 0) (mem_of_mem_nhds hU)
  exact Solution.unique (f := fun t => f ((c, z 0), t))
    (fun t ht => (h.2 t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2) hz h.1

end
end Dulac.GermFlow
