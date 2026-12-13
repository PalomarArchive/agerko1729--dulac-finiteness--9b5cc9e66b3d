module

public import Dulac.Dynamics.Collar

@[expose] public section

/-!
# The two sides of an oriented closed trajectory

This file only needs the separation conclusion from the Jordan
curve theorem. The positive and negative normal strips each have
one global side, and the sides are distinct because both meet
the curve in their closure. An arc crossing in one orientation
cannot escape from the side it enters.
-/

namespace Dulac

open Set Function Filter
open scoped Topology

/-- Two complementary open sides, each adjacent to the curve. -/
structure SeparatedSides (s A B : Set Plane) : Prop where
  open_left : IsOpen A
  open_right : IsOpen B
  disj : Disjoint A B
  cover : A ∪ B = sᶜ
  left_meets : (closure A ∩ s).Nonempty
  right_meets : (closure B ∩ s).Nonempty

namespace SeparatedSides

variable {s A B : Set Plane} {X : Plane → Plane} {γ : ℝ → Plane}

theorem symm (h : SeparatedSides s A B) : SeparatedSides s B A :=
  ⟨h.open_right, h.open_left, h.disj.symm, (union_comm _ _).trans h.cover,
    h.right_meets, h.left_meets⟩

theorem excludes (h : SeparatedSides s A B) {p : Plane} (hp : p ∈ A) : p ∉ s :=
  show p ∈ sᶜ from h.cover ▸ mem_union_left _ hp

open Collar

private theorem not_both (h : SeparatedSides s A B) (hX : ContDiff ℝ 1 X)
    (hγ : ∀ t, HasDerivAt γ (X (γ t)) t) (hs : range γ = s) (hn : ∀ t, X (γ t) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (hl : strip X γ (Ioo 0 ε) ⊆ A) (hr : strip X γ (Ioo (-ε) 0) ⊆ A) :
    False := by
  obtain ⟨x, hx, hxs⟩ := h.right_meets
  obtain ⟨t, rfl⟩ := hs.symm ▸ hxs
  have hN := strip_nhds hX hγ t (hn t) (Ioo_mem_nhds (neg_neg_of_pos hε) hε)
  obtain ⟨U, hu, ho, hm⟩ := mem_nhds_iff.mp hN
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.mp hx U ho hm
  obtain ⟨⟨a, b⟩, ⟨_, hb, hb'⟩, he⟩ := hu hy
  rcases lt_trichotomy b 0 with hn | hz | hp
  · exact disjoint_left.mp h.disj (hr ⟨(a, b), ⟨mem_univ _, hb, hn⟩, he⟩) hy'
  · subst b
    rw [normal_zero] at he
    exact h.symm.excludes hy' (hs ▸ ⟨a, he⟩)
  · exact disjoint_left.mp h.disj (hl ⟨(a, b), ⟨mem_univ _, hp, hb'⟩, he⟩) hy'

/-- The two strips occupy opposite sides, with a label independent
of the point on the trajectory. -/
theorem strips (h : SeparatedSides s A B) (hX : ContDiff ℝ 1 X)
    (hγ : ∀ t, HasDerivAt γ (X (γ t)) t)
    (hp : ∃ T : ℝ, 0 < T ∧ Periodic γ T) (hn : ∃ a b, γ a ≠ γ b) (hs : range γ = s) :
    ∃ ε : ℝ, 0 < ε ∧
      ((strip X γ (Ioo 0 ε) ⊆ A ∧ strip X γ (Ioo (-ε) 0) ⊆ B) ∨
       (strip X γ (Ioo 0 ε) ⊆ B ∧ strip X γ (Ioo (-ε) 0) ⊆ A)) := by
  have horb : IsPeriodicOrbit X s := ⟨γ, hγ, hp, hn, hs⟩
  have hv (t : ℝ) : X (γ t) ≠ 0 := horb.ne_zero hX (hs ▸ mem_range_self t)
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  obtain ⟨ε, hε, hw⟩ := uniform_width hX hγ hp hn hs
  have hchoose (I : Set ℝ) (hI : IsPreconnected I) (hnz : ∀ u ∈ I, u ≠ 0 ∧ |u| < ε) :
      strip X γ I ⊆ A ∨ strip X γ I ⊆ B := by
    apply (strip_connected hX.continuous hc hI).subset_or_subset h.open_left h.open_right h.disj
    rw [h.cover]
    rintro _ ⟨⟨t, u⟩, ⟨_, hu⟩, rfl⟩ hmem
    exact (hnz u hu).1 (hw t u (hnz u hu).2 hmem)
  have hplus := hchoose (Ioo 0 ε) isPreconnected_Ioo
    (fun u hu => ⟨hu.1.ne', by rw [abs_of_pos hu.1]; exact hu.2⟩)
  have hminus := hchoose (Ioo (-ε) 0) isPreconnected_Ioo
    (fun u hu => ⟨hu.2.ne, abs_lt.mpr ⟨hu.1, hu.2.trans hε⟩⟩)
  refine ⟨ε, hε, ?_⟩
  rcases hplus with ha | hb <;> rcases hminus with ha' | hb'
  · exact (h.not_both hX hγ hs hv hε ha ha').elim
  · exact Or.inl ⟨ha, hb'⟩
  · exact Or.inr ⟨hb, ha'⟩
  · exact (h.symm.not_both hX hγ hs hv hε hb hb').elim

/-- Every crossing enters the same open component and leaves the
other one. A first exit from the component would be a crossing in
the opposite direction. -/
theorem at_most_one (h : SeparatedSides s A B) {σ : ℝ → Plane} {I : Set ℝ}
    (hI : I.OrdConnected) (hc : ContinuousOn σ I)
    (hside : ∀ t ∈ I, σ t ∈ s → ∀ᶠ u in 𝓝 t,
      (t < u → σ u ∈ A) ∧ (u < t → σ u ∈ B)) :
    (I ∩ σ ⁻¹' s).Subsingleton := by
  suffices hn : ∀ a ∈ I ∩ σ ⁻¹' s, ∀ b ∈ I ∩ σ ⁻¹' s, ¬a < b by
    exact fun a ha b hb => le_antisymm (not_lt.mp (hn b hb a ha)) (not_lt.mp (hn a ha b hb))
  intro a ha b hb hab
  have hr : ∀ᶠ t in 𝓝[>] a, t ∈ Ioo a b ∧ σ t ∈ A := by
    filter_upwards [Ioo_mem_nhdsGT hab, (hside a ha.1 ha.2).filter_mono nhdsWithin_le_nhds]
      with t ht hu
    exact ⟨ht, hu.1 ht.1⟩
  obtain ⟨r, hr, hrA⟩ := hr.exists
  have hsub : Icc r b ⊆ I := (Icc_subset_Icc_left hr.1.le).trans (hI.out ha.1 hb.1)
  let S := Icc r b ∩ σ ⁻¹' Aᶜ
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    ((hc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc h.open_left.isClosed_compl)
    inter_subset_left
  obtain ⟨v, hv, hvmin⟩ := hS.exists_isLeast
    ⟨b, ⟨hr.2.le, le_rfl⟩, fun h' => h.excludes h' hb.2⟩
  have hrv : r < v := hv.1.1.lt_of_ne (fun he => hv.2 (he ▸ hrA))
  have hleft : ∀ᶠ t in 𝓝[<] v, σ t ∈ A := by
    filter_upwards [Ioo_mem_nhdsLT hrv] with t ht
    by_contra hn
    exact ht.2.not_ge (hvmin ⟨⟨ht.1.le, ht.2.le.trans hv.1.2⟩, hn⟩)
  have hright : ∀ᶠ t in 𝓝[<] v, σ t ∈ B := by
    by_cases hs : σ v ∈ s
    · filter_upwards [(hside v (hsub hv.1) hs).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with t ht ht'
      exact ht.2 ht'
    have hB : σ v ∈ B := (show σ v ∈ A ∪ B from h.cover.symm ▸ hs).resolve_left hv.2
    have hI' : I ∈ 𝓝[<] v := mem_of_superset (Ioo_mem_nhdsLT hrv)
      (fun t ht => hsub ⟨ht.1.le, ht.2.le.trans hv.1.2⟩)
    exact ((hc v (hsub hv.1)).mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hI')))
      (h.open_right.mem_nhds hB)
  obtain ⟨t, ht, ht'⟩ := (hleft.and hright).exists
  exact disjoint_left.mp h.disj ht ht'

/-- At most one parameter of the transverse arc belongs to the orbit.
The determinant is evaluated only where the arc intersects the orbit. -/
theorem one_crossing (h : SeparatedSides s A B) (hX : ContDiff ℝ 1 X)
    (hs : IsPeriodicOrbit X s) {σ v : ℝ → Plane} {I : Set ℝ} (hI : I.OrdConnected)
    (hc : ContinuousOn σ I) (hd : ∀ t ∈ I, σ t ∈ s → HasDerivAt σ (v t) t)
    (hsign : (∀ t ∈ I, σ t ∈ s → 0 < det (X (σ t)) (v t)) ∨
      (∀ t ∈ I, σ t ∈ s → det (X (σ t)) (v t) < 0)) :
    (I ∩ σ ⁻¹' s).Subsingleton := by
  obtain ⟨γ, hγ, hp, hn, hgs⟩ := hs
  have horb : IsPeriodicOrbit X s := ⟨γ, hγ, hp, hn, hgs⟩
  obtain ⟨ε, hε, hstrips⟩ := h.strips hX hγ hp hn hgs
  obtain ⟨C, D, hsep, hplus, hminus⟩ : ∃ C D : Set Plane, SeparatedSides s C D ∧
      strip X γ (Ioo 0 ε) ⊆ C ∧ strip X γ (Ioo (-ε) 0) ⊆ D := by
    rcases hstrips with h₁ | h₂
    · exact ⟨A, B, h, h₁⟩
    · exact ⟨B, A, h.symm, h₂⟩
  rcases hsign with hp | hn
  · apply hsep.at_most_one hI hc
    intro t ht hs
    obtain ⟨u, hu⟩ := hgs.symm ▸ hs
    have hh := (crossing hX hγ (hd t ht hs) hu.symm (horb.ne_zero hX (hu.symm ▸ hs))
      hε).1 (hp t ht hs)
    exact hh.mono fun _ he => ⟨fun hl => hplus (he.1 hl), fun hl => hminus (he.2 hl)⟩
  · apply hsep.symm.at_most_one hI hc
    intro t ht hs
    obtain ⟨u, hu⟩ := hgs.symm ▸ hs
    have hh := (crossing hX hγ (hd t ht hs) hu.symm (horb.ne_zero hX (hu.symm ▸ hs))
      hε).2 (hn t ht hs)
    exact hh.mono fun _ he => ⟨fun hl => hminus (he.1 hl), fun hl => hplus (he.2 hl)⟩

theorem one_crossing_of_transverse (h : SeparatedSides s A B) (hX : ContDiff ℝ 1 X)
    (hs : IsPeriodicOrbit X s) {σ v : ℝ → Plane} {I : Set ℝ} (hI : I.OrdConnected)
    (hd : ∀ t ∈ I, HasDerivAt σ (v t) t) (hv : ContinuousOn v I)
    (htr : ∀ t ∈ I, det (X (σ t)) (v t) ≠ 0) :
    (I ∩ σ ⁻¹' s).Subsingleton := by
  have hc : ContinuousOn σ I := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hcX := hX.continuous.comp_continuousOn hc
  have hcont : ContinuousOn (fun t => det (X (σ t)) (v t)) I :=
    (hcX.fst.mul hv.snd).sub (hcX.snd.mul hv.fst)
  apply h.one_crossing hX hs hI hc (fun t ht _ => hd t ht)
  by_cases hp : ∀ t ∈ I, 0 < det (X (σ t)) (v t)
  · exact Or.inl fun t ht _ => hp t ht
  push Not at hp
  obtain ⟨a, ha, hnonpos⟩ := hp
  right
  intro t ht _
  by_contra! hn
  obtain ⟨z, hz, he⟩ := hI.isPreconnected.intermediate_value ha ht hcont ⟨hnonpos, hn⟩
  exact htr z hz he

end SeparatedSides
end Dulac
