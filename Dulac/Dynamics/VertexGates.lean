module

public import Dulac.Dynamics.VertexDiscs

@[expose] public section

/-!
# Gates of the oriented graph

Each edge determines one departure gate and one arrival gate.
The part of the graph outside the open discs is precisely the
union of the compact arcs between these gates. In particular
outward crossings in the graph are departure gates.
-/

namespace Dulac.Vertex.Discs

open Set Function Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : E → E} {C G : Set E} {B : ∀ p : Points X G, Chart X C p.val}
  {A : ∀ s : Edges X G, Route X G s} {r : ℝ} (h : Discs C B A r)
  (s : Edges X G)

noncomputable section

def leave : ℝ := -((h.cuts (A s).source s).2.1 rfl).choose
def arrive : ℝ := ((h.cuts (A s).target s).1.1 rfl).choose

def departure : E := (A s).curve (h.leave s)
def arrival : E := (A s).curve (h.arrive s)

theorem leave_cut : Cut (fun t => (B (A s).source).scale ((A s).curve (-t))) r (-h.leave s) := by
  simpa only [leave,neg_neg] using ((h.cuts (A s).source s).2.1 rfl).choose_spec

theorem arrive_cut : Cut ((B (A s).target).scale ∘ (A s).curve) r (h.arrive s) :=
  ((h.cuts (A s).target s).1.1 rfl).choose_spec

theorem leave_neg : h.leave s < 0 := neg_pos.mp (h.leave_cut s).pos
theorem arrive_pos : 0 < h.arrive s := (h.arrive_cut s).pos

theorem departure_scale : (B (A s).source).scale (h.departure s) = r := by
  simpa only [neg_neg,departure] using (h.leave_cut s).eq

theorem arrival_scale : (B (A s).target).scale (h.arrival s) = r := (h.arrive_cut s).eq

theorem outside_iff (t : ℝ) :
    (∀ p, r ≤ (B p).scale ((A s).curve t)) ↔ t ∈ Icc (h.leave s) (h.arrive s) := by
  constructor
  · intro hall
    constructor
    · by_contra! hn
      have hl := (h.leave_cut s).after (-t) (neg_lt_neg hn)
      rw [neg_neg] at hl
      exact (hall _).not_gt hl
    · exact le_of_not_gt fun hn => (hall _).not_gt ((h.arrive_cut s).after t hn)
  intro ht p
  rcases le_total 0 t with ht₀ | ht₀
  · by_cases hp : (A s).target = p
    · subst p
      rcases ht.2.lt_or_eq with hl | rfl
      · exact ((h.arrive_cut s).before t ht₀ hl).le
      · exact (h.arrival_scale s).ge
    · exact ((h.cuts p s).1.2 (Subtype.val_injective.ne hp) _ ht₀).le
  · by_cases hp : (A s).source = p
    · subst p
      rcases ht.1.lt_or_eq with hl | rfl
      · simpa only [neg_neg] using ((h.leave_cut s).before (-t) (neg_nonneg.mpr ht₀) (neg_lt_neg hl)).le
      · exact (h.departure_scale s).ge
    · simpa only [neg_neg] using ((h.cuts p s).2.2 (Subtype.val_injective.ne hp) (-t) (neg_nonneg.mpr ht₀)).le

def middle : Set E := (A s).curve '' Icc (h.leave s) (h.arrive s)

theorem middle_compact : IsCompact (h.middle s) := isCompact_Icc.image (A s).continuous

theorem middle_subset : h.middle s ⊆ s.val :=
  image_subset_iff.mpr fun t _ => (A s).mem t

theorem middle_cover (hg : IsOrbitGraph X G) :
    {y ∈ G | ∀ p, r ≤ (B p).scale y} = ⋃ s, h.middle s := by
  ext y
  constructor
  · rintro ⟨hy,hout⟩
    have hn : X y ≠ 0 := by
      intro he
      let p : Points X G := ⟨y,hy,he⟩
      exact h.pos.not_ge ((hout p).trans_eq (B p).scale_self)
    have hm : y ∈ {x ∈ G | X x ≠ 0} := ⟨hy,hn⟩
    rw [hg.2.2.2.2.2.2] at hm
    obtain ⟨u,hu,hy'⟩ := hm
    let e : Edges X G := ⟨u,hu⟩
    have hr : y ∈ range (A e).curve := (A e).range_eq.symm ▸ hy'
    obtain ⟨t,rfl⟩ := hr
    exact mem_iUnion.mpr ⟨e,t,(h.outside_iff e t).mp hout,rfl⟩
  · intro hy
    obtain ⟨e,t,ht,rfl⟩ := mem_iUnion.mp hy
    exact ⟨(A e).mem_graph t,(h.outside_iff e t).mpr ht⟩

theorem middle_disjoint (hg : IsOrbitGraph X G) {e : Edges X G} (hne : s ≠ e) :
    Disjoint (h.middle s) (h.middle e) :=
  (hg.2.2.2.2.2.1 s.property e.property (Subtype.val_injective.ne hne)).mono
    (h.middle_subset s) (h.middle_subset e)

/-- Radial velocity in the coordinates at the given vertex. -/
def speed {p : E} (B : Chart X C p) (y : E) :=
  radial (B.coord p) (B.coord y) (B.field (B.coord y))

theorem departure_speed (hG : G ⊆ C) : 0 < speed (B (A s).source) (h.departure s) := by
  have hm := hG ((A s).mem_graph (h.leave s))
  have hi := (h.inside _ _ hm (h.departure_scale s).le).1
  have hd := (B (A s).source).scale_deriv ⟨hm,hi⟩ ((A s).ode (h.leave s))
  have hn := (h.leave_cut s).inward
  change deriv (fun t => ((B (A s).source).scale ∘ (A s).curve) (-t)) (-h.leave s) < 0 at hn
  rwa [deriv_comp_neg,neg_neg,hd.deriv,neg_neg_iff_pos] at hn

theorem arrival_speed (hG : G ⊆ C) : speed (B (A s).target) (h.arrival s) < 0 := by
  have hm := hG ((A s).mem_graph (h.arrive s))
  have hi := (h.inside _ _ hm (h.arrival_scale s).le).1
  have hd := (B (A s).target).scale_deriv ⟨hm,hi⟩ ((A s).ode (h.arrive s))
  have hn := (h.arrive_cut s).inward
  rwa [hd.deriv] at hn

theorem rim (hG : G ⊆ C) (hg : IsOrbitGraph X G) (p : Points X G) {y : E}
    (hy : y ∈ G) (hr : (B p).scale y = r) :
    (∃ e, (A e).source = p ∧ h.departure e = y) ∨
    (∃ e, (A e).target = p ∧ h.arrival e = y) := by
  have hreg : X y ≠ 0 := by
    intro hz
    rw [h.isolated p y (hG hy) hr.le hz,Chart.scale_self] at hr
    exact h.pos.ne hr
  have hm : y ∈ {x ∈ G | X x ≠ 0} := ⟨hy,hreg⟩
  rw [hg.2.2.2.2.2.2] at hm
  obtain ⟨s,hs,hys⟩ := hm
  let e : Edges X G := ⟨s,hs⟩
  have hy' : y ∈ range (A e).curve := (A e).range_eq.symm ▸ hys
  obtain ⟨t,rfl⟩ := hy'
  rcases le_total 0 t with ht | ht
  · have hp : (A e).target = p := by
      by_contra hn
      exact ((h.cuts p e).1.2 (Subtype.val_injective.ne hn) t ht).ne' hr
    subst p
    exact Or.inr ⟨e,rfl,congrArg (A e).curve ((h.arrive_cut e).unique ht hr).symm⟩
  · have he : (B p).scale ((A e).curve (- -t)) = r := by rwa [neg_neg]
    have hp : (A e).source = p := by
      by_contra hn
      exact ((h.cuts p e).2.2 (Subtype.val_injective.ne hn) _ (neg_nonneg.mpr ht)).ne' he
    subst p
    have he' := (h.leave_cut e).unique (neg_nonneg.mpr ht) he
    exact Or.inl ⟨e,rfl,congrArg (A e).curve (neg_injective he').symm⟩

theorem exit_rim (hG : G ⊆ C) (hg : IsOrbitGraph X G) (p : Points X G) {y : E}
    (hy : y ∈ G) (hr : (B p).scale y = r) (hs : 0 ≤ speed (B p) y) :
    ∃ e, (A e).source = p ∧ h.departure e = y := by
  rcases h.rim hG hg p hy hr with he | ⟨e,rfl,rfl⟩
  · exact he
  · exact (hs.not_gt (h.arrival_speed e hG)).elim

end
end Dulac.Vertex.Discs
