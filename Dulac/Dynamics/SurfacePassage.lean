module

public import Dulac.Dynamics.LocalArc

@[expose] public section

/-!
# Analytic transitions along a trajectory of the surface field

The ambient field need not be analytic. A finite arc is covered
by local analytic flows, with elapsed time fixed on the first
pieces. On the last piece the implicit function theorem supplies
an analytic time to reach a given transverse level.
-/

namespace Dulac.Surface

open Set Filter Function
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {X Y : E → E} {D : Set E} {γ : ℝ → E} {f : E × ℝ → E} {a b : ℝ}

theorem Atlas.near_arc (h : Atlas X D) (hd : ∀ t, HasDerivAt γ (X (γ t)) t)
    (hm : ∀ t, γ t ∈ closure D) (t : ℝ) :
    ∃ r > (0:ℝ), ∃ Y f, ∀ u ∈ Ioo (t-r) (t+r), ∀ v ∈ Ioo (t-r) (t+r), u < v →
      Arc X Y D f (γ u) (v-u) := by
  obtain ⟨B,hB⟩ := h _ (hm t)
  obtain ⟨f,h₀,hreg⟩ := B.local_flow hB
  have hc : ContinuousAt (fun p : ℝ × ℝ => (γ p.1,p.2-p.1)) (t,t) :=
    ((hd t).continuousAt.comp_of_eq continuousAt_fst rfl).prodMk
      (continuousAt_snd.sub continuousAt_fst)
  have hc' : Tendsto (fun p : ℝ × ℝ => (γ p.1,p.2-p.1)) (𝓝 (t,t)) (𝓝 (γ t,0)) := by
    simpa using hc.tendsto
  have he : ∀ᶠ q : ℝ × ℝ in 𝓝 (t,t),
      (∀ᶠ z in 𝓝 (γ q.1), z ∈ closure D → f (z,0) = z) ∧
      ∀ᶠ p in 𝓝 (γ q.1,q.2-q.1), FlowAt X B.vector D f p :=
    (hc.fst.tendsto.eventually h₀.eventually_nhds).and (hc'.eventually hreg.eventually_nhds)
  obtain ⟨r,hr,he'⟩ := Metric.eventually_nhds_iff.mp he
  have hnear (u v : ℝ) (hu : u ∈ Ioo (t-r) (t+r)) (hv : v ∈ Ioo (t-r) (t+r)) :
      dist (u,v) (t,t) < r := by
    simp only [Prod.dist_eq,max_lt_iff,Real.dist_eq,abs_lt]
    constructor <;> constructor <;> linarith [hu.1,hu.2,hv.1,hv.2]
  refine ⟨r,hr,B.vector,f,fun u hu v hv huv =>
    ⟨sub_pos.mpr huv,(he' (hnear u v hu hv)).1,?_⟩⟩
  intro s hs
  have hw : s+u ∈ Ioo (t-r) (t+r) := by constructor <;> linarith [hu.1,hv.2,hs.1,hs.2]
  simpa using (he' (hnear u (s+u) hu hw)).2

theorem Arc.endpoint (h : Arc X Y D f (γ a) (b-a))
    (hd : ∀ t, HasDerivAt γ (X (γ t)) t) (hm : ∀ t, γ t ∈ closure D) :
    f (γ a,b-a) = γ b := by
  simpa using h.follows (γ := fun t => γ (t+a)) (by simp) (solution_shift hd a)
    (fun t => hm (t+a)) _ (right_mem_Icc.mpr h.pos.le)

/-- An analytic extension of the finite-time passage. -/
theorem Atlas.transition (h : Atlas X D) (hd : ∀ t, HasDerivAt γ (X (γ t)) t)
    (hm : ∀ t, γ t ∈ closure D) (hab : a < b) :
    ∃ g, Transition X D (γ a) (γ b) g := by
  let P (x y : ℝ) := ∀ u v, x ≤ u → u < v → v ≤ y → ∃ g, Transition X D (γ u) (γ v) g
  have hnear (x : ℝ) : ∀ᶠ y in 𝓝 x, P x y ∧ P y x := by
    obtain ⟨r,hr,Y,f,hf⟩ := h.near_arc hd hm x
    let I := Ioo (x-r) (x+r)
    have hx : x ∈ I := ⟨sub_lt_self _ hr, lt_add_of_pos_right _ hr⟩
    have hall (u v) (hu : u ∈ I) (hv : v ∈ I) : P u v := by
      intro u' v' hu' huv hv'
      have hsub : Icc u v ⊆ I := ordConnected_Ioo.out hu hv
      have ha := hf u' (hsub ⟨hu',huv.le.trans hv'⟩) v' (hsub ⟨hu'.trans huv.le,hv'⟩) huv
      refine ⟨fun z => f (z,v'-u'),?_⟩
      rw [← ha.endpoint hd hm]
      exact ha.transition (τ := fun _ => v'-u') analyticAt_const
    exact eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy => ⟨hall _ _ hx hy,hall _ _ hy hx⟩
  have htrans (x y z : ℝ) (h₁ : P x y) (h₂ : P y z) : P x z := by
    intro u v hxu huv hvz
    rcases le_or_gt v y with hvy | hyv
    · exact h₁ u v hxu huv hvy
    rcases le_or_gt y u with hyu | huy
    · exact h₂ u v hyu huv hvz
    obtain ⟨g,hg⟩ := h₁ u y hxu huy le_rfl
    obtain ⟨k,hk⟩ := h₂ y v le_rfl hyv hvz
    exact ⟨_,hg.trans hk⟩
  have hp : P a b := isPreconnected_Icc.induction₂' P
    (fun x _ => (hnear x).filter_mono nhdsWithin_le_nhds)
    (fun x y z _ _ _ => htrans x y z) (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le)
  exact hp _ _ le_rfl hab le_rfl

theorem Arc.event (h : Arc X Y D f (γ a) (b-a))
    (hd : ∀ t, HasDerivAt γ (X (γ t)) t) (hm : ∀ t, γ t ∈ closure D)
    {g : E → ℝ} (hg : AnalyticAt ℝ g (γ b)) (htr : fderiv ℝ g (γ b) (X (γ b)) ≠ 0) :
    ∃ k, Transition X D (γ a) (γ b) k ∧ ∀ᶠ y in 𝓝 (γ a), g (k y) = g (γ b) := by
  have he := h.endpoint hd hm
  have hf := (h.good _ (right_mem_Icc.mpr h.pos.le)).self_of_nhds
  have hde : deriv (fun t => g (f (γ a,t))) (b-a) ≠ 0 := by
    have hag := hf.agree.self_of_nhds (he.symm ▸ hm b)
    rw [← he] at hg htr
    rw [show deriv (fun t => g (f (γ a,t))) (b-a) = _ from
      (hg.differentiableAt.hasFDerivAt.comp_hasDerivAt _ hf.ode).deriv, ← hag]
    exact htr
  obtain ⟨τ, ht, han, hev, _⟩ := analytic_event (hg.comp_of_eq hf.analytic he) hde
  have hh : Arc X Y D f (γ a) (τ (γ a)) := by rwa [ht]
  refine ⟨fun y => f (y,τ y),?_,?_⟩
  · simpa only [ht,he] using hh.transition han
  · exact hev.mono fun y hy => hy.trans (congrArg g he)

/-- An analytic event map near a regular transverse target. -/
theorem Atlas.event (h : Atlas X D) (hd : ∀ t, HasDerivAt γ (X (γ t)) t)
    (hm : ∀ t, γ t ∈ closure D) (hab : a < b) {g : E → ℝ}
    (hg : AnalyticAt ℝ g (γ b)) (htr : fderiv ℝ g (γ b) (X (γ b)) ≠ 0) :
    ∃ k, Transition X D (γ a) (γ b) k ∧ ∀ᶠ y in 𝓝 (γ a), g (k y) = g (γ b) := by
  obtain ⟨r,hr,Y,f,hf⟩ := h.near_arc hd hm b
  obtain ⟨c,hc,hcb⟩ := exists_between (max_lt hab (sub_lt_self b hr))
  have hb : b ∈ Ioo (b-r) (b+r) := ⟨sub_lt_self b hr,lt_add_of_pos_right b hr⟩
  have hc' : c ∈ Ioo (b-r) (b+r) := ⟨(le_max_right _ _).trans_lt hc,hcb.trans hb.2⟩
  obtain ⟨j,hj⟩ := h.transition hd hm ((le_max_left _ _).trans_lt hc)
  obtain ⟨k,hk,he⟩ := (hf c hc' b hb hcb).event hd hm hg htr
  have ht : Tendsto j (𝓝 (γ a)) (𝓝 (γ c)) := hj.base ▸ hj.analytic.continuousAt.tendsto
  exact ⟨_,hj.trans hk,ht.eventually he⟩

end Dulac.Surface
