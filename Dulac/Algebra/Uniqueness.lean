module

public import Dulac.Algebra.Leading

@[expose] public section

/-!
# Uniqueness of coefficients on the positive orthant

The argument for Lemma 4.17 works for any two systems of locally finite cutoffs,
including systems in different grids. No analyticity is used.
-/

open Filter Topology
open scoped NNReal

namespace Dulac.Algebra

variable {n : ℕ} {f g : Point (n + 1) → ℂ} {c d : Coeff n} {s t : Finset ℝ≥0} {b : ℝ≥0}

theorem Cutoff.enlarge (h : Cutoff f c b s) (hst : s ⊆ t) (ht : ∀ a ∈ t, a ≤ b) :
    Cutoff f c b t := by
  classical
  obtain ⟨hb, _, hc, δ, hδ, C, hC⟩ := h
  refine ⟨hst hb, ht, fun a ha hn => hc a ha (fun hx => hn (hst hx)), δ, hδ, C, ?_⟩
  have hz : ∀ᶠ x in orthant n, ∀ a ∈ t, a ∉ s → c a x = 0 := by
    refine (eventually_all_finset t).2 fun a ha => ?_
    by_cases he : a ∈ s
    · exact Eventually.of_forall fun _ hn => (hn he).elim
    · exact (hc a (ht a ha) he).mono fun _ hx _ => hx
  filter_upwards [hC, tendsto_init.eventually hz] with x hx he
  have heq : trunc c s x = trunc c t x :=
    Finset.sum_subset hst (fun a ha hn => by rw [he a ha hn, mul_zero])
  rwa [heq] at hx

theorem trunc_sub (c d : Coeff n) (s : Finset ℝ≥0) (x : Point (n + 1)) :
    trunc (c - d) s x = trunc c s x - trunc d s x := by
  simp only [trunc, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem weaken_estimate {r K u v : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (huv : u ≤ v) :
    K * r ^ v ≤ |K| * r ^ u :=
  mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_ge hr hr' huv)
    (Real.rpow_nonneg hr.le _) (abs_nonneg _)

theorem Cutoff.sub (h : Cutoff f c b s) (h' : Cutoff g d b s) :
    Cutoff (f - g) (c - d) b s := by
  obtain ⟨hb, hs, hc, δ, hδ, C, hC⟩ := h
  obtain ⟨_, _, hd, ε, hε, D, hD⟩ := h'
  refine ⟨hb, hs, ?_, min δ ε, lt_min hδ hε, |C| + |D|, ?_⟩
  · intro a ha hn
    filter_upwards [hc a ha hn, hd a ha hn] with x hx hy
    simp only [Pi.sub_apply, hx, hy, Pi.zero_apply, sub_self]
  · have hb1 : ∀ᶠ x in orthant (n + 1), x ∈ box (n + 1) 1 :=
      eventually_orthant.2 ⟨1, zero_lt_one, fun _ hx => hx⟩
    filter_upwards [hC, hD, hb1] with x hx hy he
    obtain ⟨hp, hlt⟩ := he (Fin.last n)
    rw [Pi.sub_apply, trunc_sub, sub_sub_sub_comm, add_mul]
    refine (norm_sub_le _ _).trans (add_le_add (hx.trans ?_) (hy.trans ?_))
    · exact weaken_estimate hp hlt.le (add_le_add_right (min_le_left _ _) _)
    · exact weaken_estimate hp hlt.le (add_le_add_right (min_le_right _ _) _)

theorem Cutoffs.sub (h : Cutoffs f c) (h' : Cutoffs g d) : Cutoffs (f - g) (c - d) := by
  classical
  intro b
  obtain ⟨s, hs⟩ := h b
  obtain ⟨t, ht⟩ := h' b
  have hu : ∀ a ∈ s ∪ t, a ≤ b := by
    intro a ha
    exact (Finset.mem_union.mp ha).elim (hs.2.1 a) (ht.2.1 a)
  exact ⟨s ∪ t, (hs.enlarge Finset.subset_union_left hu).sub
    (ht.enlarge Finset.subset_union_right hu)⟩

theorem Cutoffs.unique (h : Cutoffs f c) (h' : Cutoffs g d)
    (e : f =ᶠ[orthant (n + 1)] g) (a : ℝ≥0) : c a =ᶠ[orthant n] d a := by
  have hz : f - g =ᶠ[orthant (n + 1)] 0 := e.mono fun _ hx => sub_eq_zero.mpr hx
  exact ((h.sub h').zero_coeff hz a).mono fun _ hx => sub_eq_zero.mp hx

/-- Agreement of representatives on a box forces identical expansions. -/
theorem Expands.unique {f g : Point n → ℂ} {F G : Exponent n → ℂ}
    (h : Expands f F) (h' : Expands g G) (he : f =ᶠ[orthant n] g) : F = G := by
  induction h with
  | @nil f F h =>
    cases h' with
    | nil h' =>
      obtain ⟨x, hx⟩ := he.exists
      funext α
      rw [Subsingleton.elim α 0, ← h, ← h', ← Subsingleton.elim x 0, hx]
  | @snoc n f F c cut detect faces ih =>
    cases h' with
    | snoc d cut' _ faces' =>
      funext α
      have hEq := ih (α (Fin.last n)) (faces' _) (cut.unique cut' he _)
      simpa only [Fin.snoc_init_self] using congrFun hEq (Fin.init α)

end Dulac.Algebra
