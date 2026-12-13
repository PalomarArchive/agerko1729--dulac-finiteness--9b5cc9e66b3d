module

public import Dulac.Scales.Functions

@[expose] public section

/-! # Persistence of represented germs under monomial refinements -/

namespace Dulac.Scales

open Dulac.Algebra Dulac.ReturnMap Filter Function
open scoped Topology

noncomputable section

variable {G H J : Graph} {f : Germ}

/-- The old logarithms are positive linear combinations of the new
ones. This equality is exact, so the pullback requires no change of
analytic determination. -/
structure Refinement (G H : Graph) (M : Rows G.n H.n) : Prop where
  row : ∀ i, ∃ j, 0 < M i j
  logs : ∀ i t, G.L i t = mass (M i) (fun j => H.L j t)

def Extends (G H : Graph) : Prop := ∃ M, Refinement G H M

variable {M : Rows G.n H.n}

theorem Refinement.pow (h : Refinement G H M) (a : Exponent G.n) :
    G.pow a = H.pow (transfer M a) := by
  funext t
  simp only [Graph.pow,Graph.y,power_eq]
  change Real.exp (-mass a (fun i => G.L i t)) = Real.exp (-mass (transfer M a) (fun j => H.L j t))
  simp only [h.logs, mass_transfer]

theorem Refinement.map (h : Refinement G H M) (t : ℝ) : mapInput M 1 (H.y t) = G.y t := by
  funext i
  simp only [mapInput,Pi.one_apply,one_mul,Graph.y,power_eq]
  change Real.exp (-mass (M i) (fun j => H.L j t)) = Real.exp (-G.L i t)
  rw [h.logs]

theorem Extends.refl (G : Graph) : Extends G G := by
  refine ⟨fun i => Pi.single i 1,fun i => ⟨i,by simp⟩,?_⟩
  intro i t
  simp [mass,Pi.single_apply,apply_ite]

theorem Extends.trans (h : Extends G H) (k : Extends H J) : Extends G J := by
  obtain ⟨M,h⟩ := h
  obtain ⟨N,k⟩ := k
  refine ⟨fun i => transfer N (M i),?_,?_⟩
  · intro i
    obtain ⟨j,hj⟩ := h.row i
    obtain ⟨l,hl⟩ := k.row j
    exact ⟨l,(mul_pos hj hl).trans_le (Finset.single_le_sum (f := fun j => M i j * N j l)
      (fun _ _ => zero_le) (Finset.mem_univ j))⟩
  · intro i t
    simp only [h.logs,k.logs,mass_transfer]

theorem Extends.reg (h : Extends G H) (k : Reg G f) : Reg H f := by
  obtain ⟨M,h⟩ := h
  obtain ⟨U,hU,he⟩ := k
  exact ⟨_,hU.monomial M h.row (c := 1) (fun _ => zero_lt_one),
    by simpa only [comp_apply,h.map] using he⟩

theorem Extends.rep (h : Extends G H) (k : Rep G f) : Rep H f := by
  obtain ⟨M,hm⟩ := h
  obtain ⟨a,ha⟩ := k
  exact ⟨transfer M a,hm.pow a ▸ Extends.reg ⟨M,hm⟩ ha⟩

/-- A logarithmic scale other than the first can be compared against a
represented action of the same magnitude. All its exponentials are
already represented. The slowest scale need not satisfy either condition. -/
structure Anchor (G : Graph) (L A : Germ) : Prop where
  action : Rep G A
  exp : ∀ a : ℝ, Rep G (fun t => Real.exp (a * A t))
  rate : Ratio A L 1

def Anchored (G : Graph) := ∀ i : Fin G.n, i.val ≠ 0 → ∃ A, Anchor G (G.L i) A

theorem Anchor.carry {L R A : Germ} (h : Anchor G L A) (e : Extends G H)
    (hL : Diverges L) (he : Ratio L R 1) : Anchor H R A :=
  ⟨e.rep h.action,fun a => e.rep (h.exp a),by simpa using h.rate.trans he hL⟩

/-- A finite update realizing P keeps every earlier representation. -/
def Achieves (G : Graph) (P : Graph → Prop) : Prop := ∃ H, Extends G H ∧ Anchored H ∧ P H

theorem Anchored.achieve {P : Graph → Prop} (h : Anchored G) (hp : P G) : Achieves G P :=
  ⟨G,.refl G,h,hp⟩

theorem Achieves.bind {P Q : Graph → Prop} (h : Achieves G P)
    (k : ∀ H, Extends G H → Anchored H → P H → Achieves H Q) : Achieves G Q := by
  obtain ⟨H,hH,hA,hP⟩ := h
  obtain ⟨J,hJ,hB,hQ⟩ := k H hH hA hP
  exact ⟨J,hH.trans hJ,hB,hQ⟩

end
end Dulac.Scales
