module

public import Dulac.Dynamics.VertexChart
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# Small transverse vertex discs (Lemma 8.12)

Each complete edge has a source and a target, possibly equal.
For small positive squared radii every incident end has exactly one
transverse circle crossing, which isolates the tail of that end.
All other points of the graph are excluded from the open disc.
-/

namespace Dulac.Vertex

open Set Function Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : E → E} {C G : Set E} {p q : E} {γ : ℝ → E} {r t : ℝ}

abbrev Points (X : E → E) (G : Set E) := {p // p ∈ G ∧ X p = 0}

abbrev Edges (X : E → E) (G : Set E) := {s // IsConnection X G s}

/-- Parametrization and oriented ends of one regular connecting arc. -/
structure Route (X : E → E) (G : Set E) (s : Edges X G) where
  curve : ℝ → E
  ode : ∀ t, HasDerivAt curve (X (curve t)) t
  range_eq : range curve = s.val
  inj : Injective curve
  source : Points X G
  target : Points X G
  depart : Tendsto curve atBot (𝓝 source.val)
  arrive : Tendsto curve atTop (𝓝 target.val)

theorem route_exists (s : Edges X G) : Nonempty (Route X G s) := by
  obtain ⟨_,γ,hd,hi,hr,⟨x,hx,hx',hb⟩,⟨y,hy,hy',ht⟩⟩ := s.property
  exact ⟨⟨γ,hd,hr,hi,⟨x,hx,hx'⟩,⟨y,hy,hy'⟩,hb,ht⟩⟩

namespace Route

variable {s : Edges X G} (A : Route X G s)

theorem mem (t : ℝ) : A.curve t ∈ s.val := A.range_eq ▸ mem_range_self t

theorem mem_graph (t : ℝ) : A.curve t ∈ G := s.property.1 (A.mem t)

theorem regular (hX : LocallyLipschitz X) (t : ℝ) : X (A.curve t) ≠ 0 :=
  (s.property.regular hX (A.mem t)).2

theorem continuous : Continuous A.curve :=
  continuous_iff_continuousAt.mpr fun t => (A.ode t).continuousAt

end Route

/-- Positive time proceeds from the marked midpoint towards the end. -/
structure Cut (f : ℝ → ℝ) (r t : ℝ) : Prop where
  pos : 0 < t
  eq : f t = r
  inward : deriv f t < 0
  before : ∀ u, 0 ≤ u → u < t → r < f u
  after : ∀ u, t < u → f u < r

theorem Cut.unique {f : ℝ → ℝ} (h : Cut f r t) {u : ℝ} (hu : 0 ≤ u) (he : f u = r) : u = t :=
  le_antisymm (le_of_not_gt fun ht => (h.after u ht).ne he)
    (le_of_not_gt fun ht => (h.before u hu ht).ne' he)

private theorem cut_at_limit {f : ℝ → ℝ} (ht : Tendsto f atTop (𝓝 0))
    (hd : ∀ᶠ t in atTop, deriv f t < 0)
    (hmid : ∀ b, ∀ᶠ r in 𝓝 (0:ℝ), ∀ t ∈ Icc 0 b, r < f t) :
    ∀ᶠ r in 𝓝 (0:ℝ), 0 < r → ∃ t, Cut f r t := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp (hd.and (eventually_gt_atTop 0))
  have hb' := (hb b le_rfl).2
  have hc : ContinuousOn f (Ici b) :=
    fun t ht => (differentiableAt_of_deriv_ne_zero (hb t ht).1.ne).continuousAt.continuousWithinAt
  have hs : StrictAntiOn f (Ici b) :=
    strictAntiOn_of_deriv_neg (convex_Ici b) hc (fun t ht => (hb t (interior_subset ht)).1)
  filter_upwards [hmid b] with r hr hr'
  obtain ⟨z,hz,hz'⟩ := ((eventually_ge_atTop b).and (ht.eventually_lt_const hr')).exists
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hz (hc.mono Icc_subset_Ici_self)
    ⟨hz'.le,(hr b (right_mem_Icc.mpr hb'.le)).le⟩
  refine ⟨t,hb'.trans_le ht.1,he,(hb t ht.1).1,?_,?_⟩
  · intro u hu hu'
    rcases le_total u b with hub | hbu
    · exact hr u ⟨hu,hub⟩
    · exact he ▸ hs hbu ht.1 hu'
  · exact fun u hu => he ▸ hs ht.1 (ht.1.trans hu.le) hu

/-- A single half of an edge either crosses once or stays outside
the closed disc, according to whether its endpoint is the centre. -/
def Half (f : ℝ → ℝ) (r : ℝ) (incident : Prop) : Prop :=
  (incident → ∃ t, Cut f r t) ∧ (¬incident → ∀ t, 0 ≤ t → r < f t)

private theorem half_at_limit (B : Chart X C p) (hC : IsCompact C)
    (hγ : Continuous γ) (hm : ∀ t, γ t ∈ C) (hn : ∀ t, γ t ≠ p)
    (ht : Tendsto γ atTop (𝓝 q)) (hd : q = p → ∀ᶠ t in atTop, deriv (B.scale ∘ γ) t < 0) :
    ∀ᶠ r in 𝓝 (0:ℝ), 0 < r → Half (B.scale ∘ γ) r (q = p) := by
  have hmid (b : ℝ) : ∀ᶠ r in 𝓝 (0:ℝ), ∀ t ∈ Icc 0 b, r < (B.scale ∘ γ) t := by
    have hk : IsCompact (γ '' Icc 0 b) := isCompact_Icc.image hγ
    have he := B.avoids hk (image_subset_iff.mpr fun t _ => hm t)
      (by rintro ⟨t,_,he⟩; exact hn t he)
    exact he.mono fun r hr t ht => hr (γ t) (mem_image_of_mem γ ht)
  by_cases he : q = p
  · subst q
    have hc := B.scale_continuousAt.tendsto.comp ht
    rw [B.scale_self] at hc
    filter_upwards [cut_at_limit hc (hd rfl) hmid] with r hr hpos
    exact ⟨fun _ => hr hpos,fun h => (h rfl).elim⟩
  obtain ⟨U,V,ho,ho',hu,hv,hdis⟩ := t2_separation he
  obtain ⟨b,hb⟩ := eventually_atTop.mp (ht (ho.mem_nhds hu))
  filter_upwards [hmid b,B.shrink hC (ho'.mem_nhds hv)] with r hr hshr _
  refine ⟨fun h => (he h).elim,fun _ t ht => ?_⟩
  rcases le_total t b with htb | hbt
  · exact hr t ⟨ht,htb⟩
  · exact lt_of_not_ge fun h => disjoint_left.mp hdis (hb t hbt) (hshr _ (hm t) h)

variable {s : Edges X G}

def Cuts (B : Chart X C p) (A : Route X G s) (r : ℝ) : Prop :=
  Half (B.scale ∘ A.curve) r (A.target.val = p) ∧
  Half (fun t => B.scale (A.curve (-t))) r (A.source.val = p)

theorem Chart.cuts (B : Chart X C p) (hB : B.Diagonal) (hC : IsCompact C)
    (hG : G ⊆ C) (hX : LocallyLipschitz X) (hz : X p = 0) (A : Route X G s) :
    ∀ᶠ r in 𝓝 (0:ℝ), 0 < r → Cuts B A r := by
  have hm (t : ℝ) := hG (A.mem_graph t)
  have hn := A.regular hX
  have hne (t : ℝ) : A.curve t ≠ p := fun he => hn t (he ▸ hz)
  have hfor := half_at_limit B hC A.continuous hm hne A.arrive
    (fun he => B.inward hB (he ▸ A.arrive) A.ode hm hn)
  have hrev : A.source.val = p →
      ∀ᶠ t in atTop, deriv (B.scale ∘ (A.curve ∘ Neg.neg)) t < 0 := by
    intro he
    have h := B.outward hB (he ▸ A.depart) A.ode hm hn
    filter_upwards [tendsto_neg_atTop_atBot.eventually h] with t ht
    change deriv (fun t => (B.scale ∘ A.curve) (-t)) t < 0
    rwa [deriv_comp_neg,neg_neg_iff_pos]
  have hback := half_at_limit B hC (A.continuous.comp continuous_neg)
    (fun t => hm (-t)) (fun t => hne (-t)) (A.depart.comp tendsto_neg_atTop_atBot) hrev
  filter_upwards [hfor,hback] with r hf hb hr
  exact ⟨hf hr,hb hr⟩

/-- Disc data simultaneously valid for the entire finite graph. -/
structure Discs (C : Set E) (B : ∀ p : Points X G, Chart X C p.val)
    (A : ∀ s : Edges X G, Route X G s) (r : ℝ) : Prop where
  pos : 0 < r
  small : r < 1
  inside : ∀ p y, y ∈ C → (B p).scale y ≤ r → y ∈ interior (B p).domain ∧
    ContDiffAt ℝ 1 (B p).field ((B p).coord y)
  isolated : ∀ p y, y ∈ C → (B p).scale y ≤ r → X y = 0 → y = p.val
  disjoint : ∀ p q y, y ∈ C → (B p).scale y ≤ r → (B q).scale y ≤ r → p = q
  cuts : ∀ p s, Cuts (B p) (A s) r

theorem discs_eventually (hX : LocallyLipschitz X) (hC : IsCompact C)
    (hG : G ⊆ C) (hg : IsOrbitGraph X G) (hf : {x ∈ C | X x = 0}.Finite)
    (B : ∀ p : Points X G, Chart X C p.val) (hB : ∀ p, (B p).Diagonal)
    (A : ∀ s : Edges X G, Route X G s) :
    ∀ᶠ r in 𝓝 (0:ℝ), 0 < r → Discs C B A r := by
  have : Finite (Points X G) := hg.2.2.1.to_subtype
  have : Finite (Edges X G) := hg.2.2.2.2.1.to_subtype
  have hloc (p : Points X G) := (B p).shrink hC (inter_mem (interior_mem_nhds.mpr (B p).nhds)
    (((B p).continuousAt (B p).mem') ((B p).smooth.eventually (by simp))))
  have hiso (p : Points X G) : ∀ᶠ r in 𝓝 (0:ℝ), ∀ y ∈ C, (B p).scale y ≤ r → X y = 0 → y = p.val := by
    let S := {x ∈ C | X x = 0} \ {p.val}
    have hk : IsCompact S := (hf.subset sdiff_subset).isCompact
    filter_upwards [(B p).avoids hk (fun _ h => h.1.1) (fun h => h.2 rfl)] with r hr y hy hs hz
    by_contra hn
    exact hs.not_gt (hr y ⟨⟨hy,hz⟩,hn⟩)
  have hd (p q : Points X G) : ∀ᶠ r in 𝓝 (0:ℝ), ∀ y ∈ C,
      (B p).scale y ≤ r → (B q).scale y ≤ r → p = q := by
    by_cases he : p = q
    · exact .of_forall fun _ _ _ _ _ => he
    obtain ⟨U,V,ho,ho',hu,hv,hdis⟩ := t2_separation (Subtype.val_injective.ne he)
    filter_upwards [(B p).shrink hC (ho.mem_nhds hu), (B q).shrink hC (ho'.mem_nhds hv)]
      with r hp hq y hy hs hs'
    exact (disjoint_left.mp hdis (hp _ hy hs) (hq _ hy hs')).elim
  have hcuts (p : Points X G) (s : Edges X G) := (B p).cuts (hB p) hC hG hX p.property.2 (A s)
  filter_upwards [Iio_mem_nhds (zero_lt_one : (0:ℝ) < 1), eventually_all.mpr hloc,eventually_all.mpr hiso,
    eventually_all.mpr (fun p => eventually_all.mpr (hd p)),
    eventually_all.mpr (fun p => eventually_all.mpr (hcuts p))] with r hlt hl hi hd' hs hr
  exact ⟨hr,hlt,hl,hi,hd',fun p s => hs p s hr⟩

end Dulac.Vertex
