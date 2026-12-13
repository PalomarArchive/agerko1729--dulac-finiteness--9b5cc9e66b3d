module

public import Dulac.Dynamics.Transitions
public import Dulac.Dynamics.Passage
public import Dulac.Surface.Patch

@[expose] public section

/-!
# Analytic arcs continued through the boundary of a surface

In a small time neighbourhood the planar model can be integrated
and lifted analytically. Its extension need only agree with the
physical field on the closure of the phase space. On an arc
belonging to the physical region, nearby arcs stay physical.
-/

namespace Dulac.Surface

open Set Filter Function
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {X Y : E → E} {D : Set E} {x : E} {f : E × ℝ → E} {T : ℝ}

/-- Behaviour of the analytic solution family in one patch. -/
structure FlowAt (X Y : E → E) (D : Set E) (f : E × ℝ → E) (p : E × ℝ) : Prop where
  analytic : AnalyticAt ℝ f p
  interior : f p ∈ D → f ⁻¹' D ∈ 𝓝 p
  agree : ∀ᶠ w in 𝓝 (f p), w ∈ closure D → X w = Y w
  smooth : AnalyticAt ℝ Y (f p)
  ode : HasDerivAt (fun t => f (p.1,t)) (Y (f p)) p.2

theorem Patch.local_flow (B : Patch D x) (hm : B.Models X) :
    ∃ f : E × ℝ → E, (∀ᶠ z in 𝓝 x, z ∈ closure D → f (z,0) = z) ∧
      ∀ᶠ q in 𝓝 (x,0), FlowAt X B.vector D f q := by
  let F (p : ℝ × Plane) := B.model p.2
  have hF : AnalyticAt ℝ F (0,0) := B.analytic_model.comp_of_eq analyticAt_snd rfl
  obtain ⟨φ,U,hU,δ,hδ,hφ⟩ := GermFlow.analytic_local hF
  let ψ (q : E × ℝ) := φ ((0,B.coord q.1),q.2)
  let f := B.lift ∘ ψ
  have hinit : ∀ᶠ z in 𝓝 x, ((0:ℝ),B.coord z) ∈ U :=
    (tendsto_const_nhds.prodMk_nhds B.ct) hU
  have hb : ∀ᶠ z in 𝓝 x, ψ (z,0) = B.coord z := hinit.mono fun _ h => (hφ _ h).1
  have h₀ : ψ (x,0) = 0 := hb.self_of_nhds.trans B.c0
  refine ⟨f, ?_, ?_⟩
  · filter_upwards [hb,B.lc] with z hz hl hmem
    exact (congrArg B.lift hz).trans (hl hmem)
  have hreg : ∀ᶠ q in 𝓝 (x,(0:ℝ)), AnalyticAt ℝ ψ q ∧
      HasDerivAt (fun t => ψ (q.1,t)) (B.model (ψ q)) q.2 := by
    filter_upwards [prod_mem_nhds (hinit.and B.ac.eventually_analyticAt)
      (Ioo_mem_nhds (neg_neg_of_pos hδ) hδ)] with q hq
    obtain ⟨ha,hd⟩ := (hφ _ hq.1.1).2 _ hq.2
    exact ⟨ha.comp_of_eq ((analyticAt_const.prod (hq.1.2.comp analyticAt_fst)).prod analyticAt_snd)
      rfl,hd⟩
  have ht : Tendsto ψ (𝓝 (x,0)) (𝓝 0) := h₀ ▸ hreg.self_of_nhds.1.continuousAt.tendsto
  have ht' := B.lt.comp ht
  filter_upwards [hreg,ht.eventually B.cl,ht.eventually B.interior,ht.eventually B.al.eventually_analyticAt,
    ht'.eventually hm.eventually_nhds,ht'.eventually B.analytic_vector.eventually_analyticAt]
    with q hq hc hi ha he hsm
  refine ⟨ha.comp hq.1,fun h => hq.1.continuousAt (hi h),he,hsm,?_⟩
  change HasDerivAt (fun t => B.lift (ψ (q.1,t))) (B.vector (B.lift (ψ q))) q.2
  rw [Patch.vector, hc]
  exact ha.differentiableAt.hasFDerivAt.comp_hasDerivAt q.2 hq.2

/-- The local flow extends across every point of the closed time interval. -/
structure Arc (X Y : E → E) (D : Set E) (f : E × ℝ → E) (x : E) (T : ℝ) : Prop where
  pos : 0 < T
  start : ∀ᶠ z in 𝓝 x, z ∈ closure D → f (z,0) = z
  good : ∀ t ∈ Icc 0 T, ∀ᶠ p in 𝓝 (x,t), FlowAt X Y D f p

theorem Arc.follows (h : Arc X Y D f x T) {γ : ℝ → E} (h₀ : γ 0 = x)
    (hd : ∀ t, HasDerivAt γ (X (γ t)) t) (hm : ∀ t, γ t ∈ closure D) :
    ∀ t ∈ Icc 0 T, f (x,t) = γ t := by
  let S := {t : ℝ | f (x,t) = γ t}
  have hs : Icc 0 T ⊆ interior S ∪ interior Sᶜ := by
    intro t ht
    have hf := (h.good _ ht).self_of_nhds
    by_cases he : f (x,t) = γ t
    · left
      obtain ⟨K,U,hU,hL⟩ := (hf.smooth.contDiffAt (n := 1)).exists_lipschitzOnWith
      have hv : ∀ᶠ s in 𝓝 t, FlowAt X Y D f (x,s) :=
        (continuousAt_const.prodMk continuousAt_id).tendsto.eventually (h.good _ ht)
      have hv' : ∀ᶠ s in 𝓝 t, HasDerivAt (fun s => f (x,s)) (Y (f (x,s))) s ∧ f (x,s) ∈ U :=
        (hv.and (hf.ode.continuousAt hU)).mono fun _ hs => ⟨hs.1.ode, hs.2⟩
      have hγ : ∀ᶠ s in 𝓝 t, HasDerivAt γ (Y (γ s)) s ∧ γ s ∈ U := by
        have hU' : U ∈ 𝓝 (γ t) := he ▸ hU
        have ha : ∀ᶠ w in 𝓝 (γ t), w ∈ closure D → X w = Y w := he ▸ hf.agree
        filter_upwards [(hd t).continuousAt hU', (hd t).continuousAt.tendsto.eventually ha]
          with s hu ha'
        exact ⟨(hd s).congr_deriv (ha' (hm s)), hu⟩
      exact mem_interior_iff_mem_nhds.mpr (ODE_solution_unique_of_eventually
        (v := fun _ => Y) (s := fun _ => U) (.of_forall fun _ => hL) hv' hγ he)
    · right
      exact mem_interior_iff_mem_nhds.mpr
        ((hf.ode.continuousAt.sub (hd t).continuousAt).eventually_ne
          (sub_ne_zero.mpr he) |>.mono fun _ hn => sub_ne_zero.mp hn)
  have hbase : (0:ℝ) ∈ S := (h.start.self_of_nhds (h₀ ▸ hm 0)).trans h₀.symm
  have hdis : Disjoint (interior S) (interior Sᶜ) :=
    disjoint_compl_right.mono interior_subset interior_subset
  rcases isPreconnected_Icc.subset_or_subset isOpen_interior isOpen_interior hdis hs with ha | hb
  · exact fun t ht => show t ∈ S from interior_subset (ha ht)
  · exact (interior_subset (hb (left_mem_Icc.mpr h.pos.le)) hbase).elim

omit [CompleteSpace E] [NormedSpace ℝ E] in
private theorem uniform_arc {P : E × ℝ → Prop} {τ : E → ℝ} (ht : ContinuousAt τ x)
    (hp : 0 < τ x) (hm : ∀ t ∈ Icc 0 (τ x), ∀ᶠ p in 𝓝 (x,t), P p) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc 0 (τ y), P (y,t) := by
  have he : ∀ᶠ y in 𝓝 x, ∀ b ∈ Icc (0 : ℝ) 1, P (y,b * τ y) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro b hb
    have hb' : b * τ x ∈ Icc 0 (τ x) :=
      ⟨mul_nonneg hb.1 hp.le, mul_le_of_le_one_left hp.le hb.2⟩
    have hh : ContinuousAt (fun p : E × ℝ => (p.1, p.2 * τ p.1)) (x,b) :=
      continuousAt_fst.prodMk (continuousAt_snd.mul (ht.comp continuousAt_fst))
    exact hh.tendsto.eventually (hm _ hb')
  filter_upwards [he, ht (Ioi_mem_nhds hp)] with y hy hy'
  change 0 < τ y at hy'
  intro t ht'
  have ht'' : t / τ y ∈ Icc 0 1 := ⟨div_nonneg ht'.1 hy'.le, (div_le_one hy').mpr ht'.2⟩
  simpa only [div_mul_cancel₀ _ hy'.ne'] using hy _ ht''

omit [CompleteSpace E] in
theorem Arc.nearby {τ : E → ℝ} (h : Arc X Y D f x (τ x)) (ht : ContinuousAt τ x) :
    ∀ᶠ w in 𝓝 x, Arc X Y D f w (τ w) := by
  have he := uniform_arc (P := fun q => ∀ᶠ p in 𝓝 q, FlowAt X Y D f p) ht h.pos
    (fun t hmem => (h.good t hmem).eventually_nhds)
  filter_upwards [ht (Ioi_mem_nhds h.pos), h.start.eventually_nhds, he] with w hw hs hg
  exact ⟨hw, hs, hg⟩

theorem Arc.transition {τ : E → ℝ} (h : Arc X Y D f x (τ x)) (ht : AnalyticAt ℝ τ x) :
    Transition X D x (f (x,τ x)) (fun z => f (z,τ z)) := by
  have hfin := (h.good _ (right_mem_Icc.mpr h.pos.le)).self_of_nhds
  refine ⟨rfl, hfin.analytic.comp_of_eq (analyticAt_id.prod ht) rfl, ?_⟩
  filter_upwards [h.nearby ht.continuousAt, ht.eventually_analyticAt] with w hw ht' s hs hsub hm
  obtain ⟨γ, h₀, hd, hmem⟩ := hs.orbitInvariant w hm
  have he := hw.follows h₀ hd (fun t => subset_closure (hsub (hmem t)))
  have hall (t : ℝ) (hmem' : t ∈ Icc 0 (τ w)) : f (w,t) ∈ s := by
    rw [he t hmem']
    exact hmem t
  refine ⟨hall _ (right_mem_Icc.mpr hw.pos.le), fun U ho hU => ?_⟩
  have hu : ∀ t ∈ Icc 0 (τ w), ∀ᶠ p in 𝓝 (w,t), f p ∈ D ∩ U := by
    intro t hmem'
    have hf := (hw.good t hmem').self_of_nhds
    have hm' := hall t hmem'
    exact inter_mem (hf.interior (hsub hm')) (hf.analytic.continuousAt (ho.mem_nhds (hU hm')))
  filter_upwards [hw.nearby ht'.continuousAt, uniform_arc ht'.continuousAt hw.pos hu]
    with z hz hzU hD
  refine ⟨τ z, fun t => f (z,t), hz.pos, hz.start.self_of_nhds (subset_closure hD), rfl, ?_⟩
  intro t hmem'
  have hf := (hz.good t hmem').self_of_nhds
  have hm' := hzU t hmem'
  exact ⟨hf.ode.congr_deriv (hf.agree.self_of_nhds (subset_closure hm'.1)).symm, hm'⟩

end Dulac.Surface
