module

public import Dulac.Surface.Phase

@[expose] public section

/-! # Termination of the global resolution (§7.3) -/

namespace Dulac.Surface.Phase

open Set Filter
open scoped Topology ContDiff

noncomputable section

variable {V : Phase} {n : ℕ}

/-- The points still requiring depth greater than n. -/
def remaining (V : Phase) (n : ℕ) := {x ∈ closure V.D | ¬ Depth V.X V.D x n}

theorem Bounded.remaining_subset (h : V.Bounded (n+1)) : V.remaining n ⊆ vertices V.X V.D := by
  rintro x ⟨hx,hn⟩
  refine ⟨hx,by_contra fun hz => hn ?_⟩
  exact ((h x hx).regular hx hz).mono (Nat.zero_le _)

theorem Bounded.remove (h : V.Bounded (n+1)) {p : V.E} (hp : p ∈ V.remaining n) :
    ∃ W : Phase, Chain V W ∧ W.Bounded (n+1) ∧ (W.remaining n).ncard < (V.remaining n).ncard := by
  obtain ⟨F⟩ := (h p hp.1).step.resolve_left hp.2
  obtain ⟨Y,hY,he,hv,ho⟩ := F.extend V.energy (fun x hx => ⟨_,h x hx⟩)
  have hs : ContDiff ℝ 1 Y := hY.of_le (by simp)
  let W := V.lift p _ Y hs he
  have hz := h.remaining_subset hp
  have hW : W.Bounded (n+1) := by
    change ∀ y ∈ closure (V.energy.lifted V.D p), Depth Y (V.energy.lifted V.D p) y (n+1)
    rintro ⟨x,v⟩ hy
    by_cases hx : x = p
    · subst x
      exact (hv v hy).mono (Nat.le_succ n)
    · have heq : V.energy.up p x = (x,v) := V.energy.off hy hx
      rw [← heq]
      exact ho x hx _ (h x (V.energy.proj_mem hy))
  let R := {y ∈ closure (V.energy.lifted V.D p) | ¬ Depth Y (V.energy.lifted V.D p) y n}
  have hr : R ⊆ V.energy.up p '' (V.remaining n \ {p}) := by
    rintro ⟨x,v⟩ ⟨hy,hn⟩
    have hx : x ≠ p := by rintro rfl; exact hn (hv _ hy)
    have heq : V.energy.up p x = (x,v) := V.energy.off hy hx
    exact ⟨x,⟨⟨V.energy.proj_mem hy,fun hd => hn (heq ▸ ho x hx _ hd)⟩,hx⟩,heq⟩
  have hf := h.finite.subset h.remaining_subset
  have hm := ncard_le_ncard hr (hf.sdiff.image _)
  rw [ncard_image_of_injective _ (V.energy.injective_up p), ncard_sdiff_singleton_of_mem hp] at hm
  have hpos := (ncard_pos hf).mpr ⟨p,hp⟩
  refine ⟨W,.step V p hz _ Y hs he (.refl W),hW,?_⟩
  change R.ncard < (V.remaining n).ncard
  omega

/-- Each blow-up at maximal depth removes one of finitely many centres
and all the points over it have smaller depth. -/
theorem Bounded.reduce (h : V.Bounded (n+1)) : ∃ W, Chain V W ∧ W.Bounded n := by
  suffices ∀ m : ℕ, ∀ U : Phase, U.Bounded (n+1) → (U.remaining n).ncard = m →
      ∃ W, Chain U W ∧ W.Bounded n from this _ V h rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro U hU he
    by_cases hr : (U.remaining n).Nonempty
    · obtain ⟨p,hp⟩ := hr
      obtain ⟨W,hc,hw,hl⟩ := hU.remove hp
      obtain ⟨T,hT,ht⟩ := ih _ (he ▸ hl) W hw rfl
      exact ⟨T,hc.trans hT,ht⟩
    · exact ⟨U,.refl U,fun x hx => by_contra fun hn => hr ⟨x,hx,hn⟩⟩

/-- A finite sequence of real oriented point blow-ups suffices. -/
theorem Bounded.resolve (h : V.Bounded n) : ∃ W, Chain V W ∧ W.Bounded 0 := by
  induction n generalizing V with
  | zero => exact ⟨V,.refl V,h⟩
  | succ n ih =>
    obtain ⟨W,hc,hw⟩ := h.reduce
    obtain ⟨T,hT,ht⟩ := ih hw
    exact ⟨T,hc.trans hT,ht⟩

theorem resolve (V : Phase)
    (h : ∀ x ∈ closure V.D, ∃ B : Patch V.D x,
      B.Models V.X ∧ B.Boundary ∧ (Resolution.zeros B.P B.Q).Finite) :
    ∃ W, Chain V W ∧ W.Bounded 0 := by
  have hd : ∀ x ∈ closure V.D, ∃ n, Depth V.X V.D x n := by
    intro x hx
    obtain ⟨B,hm,hb,hf⟩ := h x hx
    obtain ⟨n,hn⟩ := (Resolution.resolved hf).finite_depth
    exact ⟨n,B,hm,hb,hf,hn⟩
  obtain ⟨n,hn⟩ := Depth.uniform V.compact hd
  exact Bounded.resolve (V := V) hn

end
end Dulac.Surface.Phase
