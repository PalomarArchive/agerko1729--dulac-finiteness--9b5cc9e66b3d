module

public import Dulac.Surface.Swap
public import Dulac.Surface.OffCentre
public import Dulac.Resolution.Finite

@[expose] public section

/-! # Local depth and finiteness of the set of vertices -/

namespace Dulac.Surface

open Resolution Filter Set Function
open scoped Topology

noncomputable section

theorem real_zero (p q : Poly) (u : Plane) :
    ((u.1 : ℂ),(u.2 : ℂ)) ∈ zeros p q ↔ field p q u = 0 := by
  simp [zeros, Geometry.v2_real, field, Prod.ext_iff]

theorem center_zero (p q : Poly) : (0,0) ∈ zeros p q ↔ field p q 0 = 0 := by
  simpa using real_zero p q 0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Set E} {x : E} {X : E → E}

theorem Patch.zero_iff [CompleteSpace E] (B : Patch D x) (h : B.Models X) (hx : x ∈ closure D) :
    X x = 0 ↔ (0,0) ∈ zeros B.P B.Q := by
  rw [center_zero]
  constructor
  · intro hz
    have he := (B.push h).self_of_nhds hx
    rw [hz, map_zero, B.c0, model] at he
    exact (smul_eq_zero.mp he.symm).resolve_left B.nz
  · intro hz
    rw [h.self_of_nhds hx,vector,B.c0,model,hz,smul_zero,map_zero]

def vertices (X : E → E) (D : Set E) := {x ∈ closure D | X x = 0}

theorem Patch.local_vertices [CompleteSpace E] (B : Patch D x) (hm : B.Models X)
    (hf : (zeros B.P B.Q).Finite) :
    ∃ A : Set E, A.Finite ∧ ∀ᶠ y in 𝓝 x, y ∈ vertices X D → y ∈ A := by
  let f := fun z : ℂ × ℂ => B.lift (z.1.re,z.2.re)
  refine ⟨_,hf.image f,?_⟩
  filter_upwards [B.lc,B.push hm,B.ct.eventually (B.ar.continuousAt.eventually_ne B.nz)]
    with y hl hp hn hy
  have he := hp hy.1
  rw [hy.2,map_zero,model] at he
  have hz := (smul_eq_zero.mp he.symm).resolve_left hn
  exact ⟨_, (real_zero _ _ _).mpr hz,hl hy.1⟩

theorem finite_vertices [CompleteSpace E] (hc : IsCompact (closure D))
    (h : ∀ x ∈ closure D, ∃ B : Patch D x, B.Models X ∧ (zeros B.P B.Q).Finite) :
    (vertices X D).Finite := by
  classical
  have hl (x : E) (hx : x ∈ closure D) :
      ∃ A : Set E, A.Finite ∧ ∀ᶠ y in 𝓝 x, y ∈ vertices X D → y ∈ A := by
    obtain ⟨B,hm,hf⟩ := h x hx
    exact B.local_vertices hm hf
  choose A hf he using hl
  obtain ⟨T,hT⟩ := hc.elim_nhds_subcover' (fun x hx => {y | y ∈ vertices X D → y ∈ A x hx}) he
  refine (T.finite_toSet.biUnion (fun (x : closure D) _ => hf x x.property)).subset fun y hy => ?_
  obtain ⟨x,hx,hm⟩ := mem_iUnion₂.mp (hT hy.1)
  exact mem_iUnion₂.mpr ⟨x,hx,hm hy⟩

def Depth (X : E → E) (D : Set E) (x : E) (n : ℕ) : Prop :=
  ∃ B : Patch D x, B.Models X ∧ B.Boundary ∧ (zeros B.P B.Q).Finite ∧ Stage n B.P B.Q

theorem Depth.mono {m n : ℕ} (h : Depth X D x m) (hle : m ≤ n) : Depth X D x n := by
  obtain ⟨B,hb,hc,hf,hs⟩ := h
  exact ⟨B,hb,hc,hf,hs.mono hle⟩

theorem Depth.regular [CompleteSpace E] {m : ℕ} (h : Depth X D x m)
    (hx : x ∈ closure D) (hn : X x ≠ 0) : Depth X D x 0 := by
  obtain ⟨B,hb,hc,hf,_⟩ := h
  exact ⟨B,hb,hc,hf,.inl (mt (B.zero_iff hb hx).mpr hn)⟩

theorem Depth.finite [CompleteSpace E] (hc : IsCompact (closure D))
    (h : ∀ x ∈ closure D, ∃ n, Depth X D x n) : (vertices X D).Finite := by
  apply finite_vertices hc
  intro x hx
  obtain ⟨_,B,hm,_,hf,_⟩ := h x hx
  exact ⟨B,hm,hf⟩

theorem Depth.uniform [CompleteSpace E] (hc : IsCompact (closure D))
    (h : ∀ x ∈ closure D, ∃ n, Depth X D x n) :
    ∃ n, ∀ x ∈ closure D, Depth X D x n := by
  classical
  have h' : ∀ x, ∃ n, x ∈ closure D → Depth X D x n := by
    intro x
    by_cases hx : x ∈ closure D
    · obtain ⟨n,hn⟩ := h x hx
      exact ⟨n,fun _ => hn⟩
    · exact ⟨0,fun hy => (hx hy).elim⟩
  choose f hf using h'
  obtain ⟨n,hn⟩ := ((Depth.finite hc h).image f).bddAbove
  refine ⟨n,fun x hx => ?_⟩
  by_cases hz : X x = 0
  · exact (hf x hx).mono (hn ⟨x,⟨hx,hz⟩,rfl⟩)
  · exact ((hf x hx).regular hx hz).mono (Nat.zero_le _)

end
end Dulac.Surface
