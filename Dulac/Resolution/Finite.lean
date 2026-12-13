module

public import Dulac.Resolution.Termination

@[expose] public section

/-! # Finite depth and application to the compactified field -/

namespace Dulac.Resolution

open MvPolynomial Set
open Dulac.Geometry (v2)

noncomputable section

/-- A uniform upper bound on the depth of a local resolution. An axis
exchange also counts as a step. The two blow-up charts cover all real
directions and only finitely many directions can be singular. -/
def Stage : ℕ → Poly → Poly → Prop
  | 0, p, q => (0,0) ∉ zeros p q ∨ Inv p q 0
  | n+1, p, q => Stage n p q ∨ Stage n (flip q) (flip p) ∨
      ∃ (h : Initial p q) (A : h.Chart) (B : h.swap.Chart),
        (0,0) ∈ zeros p q ∧ (zeros p q).Finite ∧
        (∀ a : ℝ, (0, (a : ℂ)) ∈ zeros A.r A.s → Stage n (shift A.r a) (shift A.s a)) ∧
        Stage n B.r B.s

theorem Stage.mono {p q : Poly} {m n : ℕ} (h : Stage m p q) (hm : m ≤ n) : Stage n p q := by
  induction n, hm using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact Or.inl ih

theorem finite_directions {r s : Poly} (h : (zeros r s).Finite) :
    {a : ℝ | (0, (a : ℂ)) ∈ zeros r s}.Finite := by
  have hi : Function.Injective (fun a : ℝ => ((0 : ℂ), (a : ℂ))) :=
    fun _ _ he => Complex.ofReal_injective (congrArg Prod.snd he)
  exact h.preimage hi.injOn

theorem Resolved.finite_depth {p q : Poly} (h : Resolved p q) : ∃ n, Stage n p q := by
  classical
  induction h with
  | regular h => exact ⟨0,.inl h⟩
  | elementary h => exact ⟨0,.inr h⟩
  | exchange _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n+1, Or.inr (Or.inl hn)⟩
  | blow h A B hz hZ _ _ ih iv =>
    obtain ⟨m,hm⟩ := iv
    let S := {a : ℝ | (0,(a : ℂ)) ∈ zeros A.r A.s}
    have hS : S.Finite := finite_directions (A.trans.finite hZ)
    have hd : ∀ a : ℝ, ∃ n, a ∈ S → Stage n (shift A.r a) (shift A.s a) := by
      intro a
      by_cases ha : a ∈ S
      · obtain ⟨n,hn⟩ := ih a ha
        exact ⟨n, fun _ => hn⟩
      · exact ⟨0, fun he => (ha he).elim⟩
    choose f hf using hd
    obtain ⟨N,hN⟩ := (hS.image f).bddAbove
    refine ⟨max m N + 1, Or.inr (Or.inr ⟨h,A,B,hz,hZ,?_,hm.mono (le_max_left _ _)⟩)⟩
    exact fun a ha => (hf a ha).mono ((hN ⟨a,ha,rfl⟩).trans (le_max_right _ _))

def centered (p : Poly) (u : Plane) := subst p (X 0 + C u.1) (X 1 + C u.2)

@[simp] theorem v2_centered (p : Poly) (u : Plane) (x y : ℂ) :
    v2 (centered p u) x y = v2 p (x + u.1) (y + u.2) := by simp [centered]

theorem finite_centered {p q : Poly} (h : (zeros p q).Finite) (u : Plane) :
    (zeros (centered p u) (centered q u)).Finite := by
  refine (h.image (fun z => (z.1-(u.1 : ℂ),z.2-(u.2 : ℂ)))).subset ?_
  rintro ⟨x,y⟩ hz
  exact ⟨(x+u.1,y+u.2), by simpa [zeros] using hz, by simp⟩

theorem finite_local_resolution {p q : Poly} (h : (zeros p q).Finite) (u : Plane) :
    ∃ n, Stage n (centered p u) (centered q u) :=
  (resolved (finite_centered h u)).finite_depth

/-- Includes points in charts centred at infinity. -/
theorem sphere_local_resolution {p q : Poly} (h : IsRelPrime p q)
    (w : Geometry.Form p q) (k : Geometry.Axis) (u : Plane) :
    ∃ n, Stage n (centered (w.generator k).1 u) (centered (w.generator k).2 u) :=
  finite_local_resolution (w.finite_generator_zeros h k) u

end
end Dulac.Resolution
