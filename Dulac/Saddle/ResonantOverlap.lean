module

public import Dulac.Saddle.ResonantExpansion
public import Dulac.Summability.PrimitiveBound
public import Dulac.Summability.Compare

@[expose] public section

/-!
# The scalar solutions agree on common directional domains

Each path is canonical. Comparing two solutions requires uniqueness
only for the scalar resolvent and for the primitive with trace zero.
-/

noncomputable section

open Set Filter Topology Dulac.Summability

namespace Dulac.Saddle.Resonance

variable {P : Problem} (S T : Solver P)

structure Overlap where
  A : Domain
  order : A.k = P.k
  left : A.common ⊆ S.A.common
  right : A.common ⊆ T.A.common



def Solver.overlap : Overlap S T := by
  let A : Domain := ⟨P.k,P.rank,max S.A.a T.A.a,S.A.pos.trans_le (le_max_left _ _),
    max_lt S.A.small T.A.small,max S.A.L T.A.L,S.A.large.trans (le_max_left _ _)⟩
  exact ⟨A,rfl,Domain.common_subset S.order.symm (le_max_left _ _) (le_max_left _ _),
    Domain.common_subset T.order.symm (le_max_right _ _) (le_max_right _ _)⟩

namespace Overlap
variable {S T} (H : Overlap S T)

def Matches (s : S.State) (t : T.State) : Prop :=
  s.i = t.i ∧ EqOn s.p.value t.p.value H.A.common

variable {s : S.State} {t : T.State}

theorem solve_eq (h : H.Matches s t) : EqOn s.solve.value t.solve.value H.A.common := by
  by_cases hi : s.i = 0
  · intro z hz
    rw [s.solve_zero hi,t.solve_zero (h.1.symm.trans hi),Solver.value_baseTerm,Solver.value_baseTerm]
  have ht : t.i ≠ 0 := h.1 ▸ hi
  have hr : s.rate = t.rate := congrArg (fun j ↦ j.rate P.c) h.1
  have hn : s.rate ≠ 0 := abs_pos.mp (P.gap_pos.trans_le (Channel.rate_gap hi P.leading))
  let f := s.solve.value - t.solve.value
  have hs' := s.solve.diff.mono H.left
  have ht' := t.solve.diff.mono H.right
  have hh : ∀ z ∈ H.A.common, ‖f z‖ ≤ s.solve.cost + t.solve.cost := fun z hz ↦
    (norm_sub_le _ _).trans (add_le_add (s.solve.norm_value (H.left hz))
      (t.solve.norm_value (H.right hz)))
  have he (z : ℂ) (hz : z ∈ H.A.common) : ‖H.A.op s.rate f z‖ ≤ 0 := by
    have hv := H.A.isOpen_common.mem_nhds hz
    have h₁ := (s.solve_spec hi).2 _ (H.left hz)
    have h₂ := (t.solve_spec ht).2 _ (H.right hz)
    rw [norm_le_zero_iff]
    unfold Domain.op at *
    rw [H.order]
    rw [S.order,h.2 hz] at h₁
    rw [T.order,←hr] at h₂
    unfold f
    rw [deriv_sub (hs'.differentiableAt hv) (ht'.differentiableAt hv),Pi.sub_apply]
    linear_combination h₁-h₂
  intro x hx
  have hzero := H.A.bound_solution hn (hs'.sub ht') hh he hx
  rwa [mul_zero,norm_le_zero_iff,Pi.sub_apply,sub_eq_zero] at hzero

theorem correction_eq (h : H.Matches s t) :
    EqOn s.correction.value t.correction.value H.A.common := by
  classical
  by_cases hi : s.i = 0
  · let f := s.correction.value - t.correction.value
    have hs' := s.correction.diff.mono H.left
    have ht' := t.correction.diff.mono H.right
    have hd (z : ℂ) (hz : z ∈ H.A.common) : ‖deriv f z‖ ≤ 0 := by
      have hv := H.A.isOpen_common.mem_nhds hz
      unfold f
      rw [deriv_sub (hs'.differentiableAt hv) (ht'.differentiableAt hv)]
      simp only [Solver.State.correction,hi,h.1.symm.trans hi,↓reduceIte,
        (s.p.hasDerivAt_primitive S.pos.le S.disk (H.left hz)).deriv,
        (t.p.hasDerivAt_primitive T.pos.le T.disk (H.right hz)).deriv,h.2 hz,sub_self,norm_zero,le_refl]
    have hlim : Tendsto f (𝓝[H.A.common] 0) (𝓝 0) := by
      have hh := (s.correction.trace.mono_left (nhdsWithin_mono _ H.left)).sub
        (t.correction.trace.mono_left (nhdsWithin_mono _ H.right))
      rw [s.correction_zero,t.correction_zero,sub_zero] at hh
      exact hh
    intro x hx
    have hzero := H.A.bound_primitive (hs'.sub ht') hlim hd hx
    rwa [zero_mul,norm_le_zero_iff,Pi.sub_apply,sub_eq_zero] at hzero
  · have ht : t.i ≠ 0 := h.1 ▸ hi
    intro z hz
    simp only [Solver.State.correction,hi,ht,↓reduceIte,Solver.value_times,H.solve_eq h hz]

lemma child_eq (h : H.Matches s t) (j : Branch) : H.Matches (s.child j) (t.child j) := by
  rcases j with u | j
  · refine ⟨h.1,?_⟩
    intro z hz
    change (S.times s.solve (-s.i.damping P.k) P.k).value z =
      (T.times t.solve (-t.i.damping P.k) P.k).value z
    rw [Solver.value_times,Solver.value_times,h.1,H.solve_eq h hz]
  · change H.Matches (s.addTerm j) (t.addTerm j)
    constructor
    · simp only [Solver.State.addTerm,h.1]
    · intro z hz
      simp only [Solver.State.addTerm,Solver.value_times,Solver.State.rate,h.1,H.solve_eq h hz]

lemma path_eq (i : Path) : H.Matches (S.node i) (T.node i) := by
  obtain ⟨n,i⟩ := i
  change H.Matches (S.tree.eval n i) (T.tree.eval n i)
  induction n with
  | zero =>
    change H.Matches (S.start i) (T.start i)
    refine ⟨rfl,?_⟩
    intro z hz
    simp only [Solver.start,Solver.value_baseTerm]
  | succ n ih =>
    exact H.child_eq (ih i.1) i.2

end Overlap
end Dulac.Saddle.Resonance
