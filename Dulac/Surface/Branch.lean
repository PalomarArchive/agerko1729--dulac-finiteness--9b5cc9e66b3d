module

public import Dulac.Surface.Depth

@[expose] public section

/-! # All branches of one global blow-up -/

namespace Dulac.Surface

open Resolution Set Function Filter
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Set E} {x p : E} {X : E → E} {n : ℕ}

noncomputable section

/-- The first actual blow-up of a local resolution. -/
structure Branch (X : E → E) (D : Set E) (p : E) (n : ℕ) where
  B : Patch D p
  hm : B.Models X
  hb : B.Boundary
  hf : (zeros B.P B.Q).Finite
  hz : (0,0) ∈ zeros B.P B.Q
  initial : Initial B.P B.Q
  hor : initial.Chart
  ver : initial.swap.Chart
  lower : ∀ a : ℝ, Stage n (shift hor.r a) (shift hor.s a)
  vertical : Stage n ver.r ver.s

theorem Depth.step [CompleteSpace E] (h : Depth X D p (n+1)) :
    Depth X D p n ∨ Nonempty (Branch X D p n) := by
  obtain ⟨B,hm,hb,hf,hs⟩ := h
  rcases hs with h | h | ⟨i,A,T,hz,_,hh,hv⟩
  · exact .inl ⟨B,hm,hb,hf,h⟩
  · exact .inl ⟨B.swap,B.models_swap hm,B.boundary_swap hb,finite_flip hf,h⟩
  · refine .inr ⟨⟨B,hm,hb,hf,hz,i,A,T,?_,hv⟩⟩
    intro a
    by_cases ha : (0,(a : ℂ)) ∈ zeros A.r A.s
    · exact hh a ha
    · have h₀ : Stage 0 (shift A.r a) (shift A.s a) := by
        left
        simpa [zeros] using ha
      exact h₀.mono (Nat.zero_le n)

def Pending (X : E → E) (D : Set E) (x : E) (n : ℕ) : Prop :=
  ∃ B : Patch D x, B.OnPhysical X ∧ B.Boundary ∧ (zeros B.P B.Q).Finite ∧ Stage n B.P B.Q

theorem Pending.depth [CompleteSpace E] {Y : E → E} (h : Pending X D x n)
    (hc : Continuous Y) (he : EqOn Y X D) : Depth Y D x n := by
  obtain ⟨B,hm,hh⟩ := h
  exact ⟨B,B.models hm hc he,hh⟩

theorem Depth.pending_off [CompleteSpace E] (h : Depth X D x n)
    (S : Energy E) (k : ℕ) (hn : x ≠ p) :
    Pending (S.transport p k X) (S.lifted D p) (S.up p x) n := by
  obtain ⟨B,hm,hb,hf,hd⟩ := h
  exact ⟨B.off S k hn,B.transport_off S k hn hm,B.boundary_off S k hn hb,hf,hd⟩

namespace Branch

variable (F : Branch X D p n) (S : Energy E)

theorem exceptional [CompleteSpace E] (v : E) (hv : (p,v) ∈ closure (S.lifted D p)) :
    Pending (S.transport p F.initial.power X) (S.lifted D p) (p,v) n := by
  obtain ⟨G⟩ := F.B.frame
  by_cases h : (G.dir (p,v)).1 = 0
  · obtain ⟨L⟩ := F.B.swap.frame
    have he := F.B.dir_swap G L v
    have h₂ : (L.dir (p,v)).2 = 0 := (congrArg Prod.snd he).trans h
    have h₁ : (L.dir (p,v)).1 ≠ 0 := fun hh =>
      (L.exceptional S hv).2 (Prod.ext hh h₂)
    have hT := Tilt.exists_of_ne hv h₁
    rw [h₂,zero_div] at hT
    obtain ⟨H⟩ := hT
    have ht : Transform F.B.swap.P F.B.swap.Q 0 F.initial.power F.ver.r F.ver.s := by
      rw [← Initial.power_swap F.initial]
      exact F.ver.trans
    exact ⟨H.patch _ _ _,H.transport ht (F.B.models_swap F.hm),
      H.boundary _ _ _ (F.B.boundary_swap F.hb),ht.finite (finite_flip F.hf),F.vertical⟩
  · obtain ⟨H⟩ := Tilt.exists_of_ne hv h
    have ht := F.hor.trans.translate ((G.dir (p,v)).2 / (G.dir (p,v)).1)
    exact ⟨H.patch _ _ _,H.transport ht F.hm,H.boundary _ _ _ F.hb,ht.finite F.hf,F.lower _⟩

theorem extend [FiniteDimensional ℝ E] (h : ∀ x ∈ closure D, ∃ m, Depth X D x m) :
    ∃ Y, ContDiff ℝ ∞ Y ∧ EqOn Y (S.transport p F.initial.power X) (S.lifted D p) ∧
      (∀ v, (p,v) ∈ closure (S.lifted D p) → Depth Y (S.lifted D p) (p,v) n) ∧
      (∀ x, x ≠ p → ∀ m, Depth X D x m → Depth Y (S.lifted D p) (S.up p x) m) := by
  have hall : ∀ y ∈ closure (S.lifted D p), ∃ m,
      Pending (S.transport p F.initial.power X) (S.lifted D p) y m := by
    rintro ⟨x,v⟩ hy
    by_cases hx : x = p
    · subst x; exact ⟨n,F.exceptional S v hy⟩
    · obtain ⟨m,hm⟩ := h x (S.proj_mem hy)
      have he : S.up p x = (x,v) := S.off hy hx
      exact ⟨m,he ▸ hm.pending_off S _ hx⟩
  have he : ∀ y ∈ closure (S.lifted D p), ∃ B : Patch (S.lifted D p) y,
      B.OnPhysical (S.transport p F.initial.power X) := by
    intro y hy
    obtain ⟨_,B,hB,_⟩ := hall y hy
    exact ⟨B,hB⟩
  obtain ⟨Y,hY,hEq,_⟩ := Surface.extend he
  exact ⟨Y,hY,hEq,fun v hv => (F.exceptional S v hv).depth hY.continuous hEq,
    fun x hx m hm => (hm.pending_off S _ hx).depth hY.continuous hEq⟩

end Branch
end
end Dulac.Surface
