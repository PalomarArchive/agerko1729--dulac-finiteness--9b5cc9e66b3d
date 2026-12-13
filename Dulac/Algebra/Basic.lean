module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Order.PiLex

@[expose] public section

/-!
# Positive orthant germs and reverse lexicographic monomials

The input parameter can tend to any filter, including the right neighbourhood of zero.
Coordinates are numbered from zero in Lean. The final coordinate is the fastest one.
-/

open Filter Topology
open scoped NNReal

namespace Dulac.Algebra

abbrev Point (n : ℕ) := Fin n → ℝ
abbrev Exponent (n : ℕ) := Fin n → ℝ≥0

/-- The open positive box in Definition 4.16. -/
def box (n : ℕ) (δ : ℝ) : Set (Point n) :=
  {x | ∀ i, 0 < x i ∧ x i < δ}

/-- Two representatives determine the same orthant germ iff they agree at this filter. -/
def orthant (n : ℕ) : Filter (Point n) :=
  ⨅ δ ∈ Set.Ioi (0 : ℝ), 𝓟 (box n δ)

variable {n : ℕ}

theorem box_mono : Monotone (box n) :=
  fun _ _ h _ hx i => ⟨(hx i).1, (hx i).2.trans_le h⟩

theorem orthant_basis (n : ℕ) : (orthant n).HasBasis (fun δ : ℝ => 0 < δ) (box n) := by
  refine hasBasis_biInf_principal (S := Set.Ioi (0 : ℝ)) ?_ ⟨1, by simp⟩
  intro δ hδ ε hε
  exact ⟨min δ ε, Set.mem_Ioi.mpr (lt_min hδ hε), box_mono (min_le_left _ _), box_mono (min_le_right _ _)⟩

instance (n : ℕ) : (orthant n).NeBot :=
  (orthant_basis n).neBot_iff.mpr fun {δ} hδ =>
    ⟨fun _ => δ / 2, fun _ => ⟨half_pos hδ, half_lt_self hδ⟩⟩

theorem eventually_orthant {p : Point n → Prop} :
    (∀ᶠ x in orthant n, p x) ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ box n δ, p x :=
  (orthant_basis n).eventually_iff

theorem eventually_pos (n : ℕ) : ∀ᶠ x in orthant n, ∀ i, 0 < x i :=
  eventually_orthant.2 ⟨1, zero_lt_one, fun _ hx i => (hx i).1⟩

theorem snoc_mem_box {x : Point n} {y δ : ℝ} (hx : x ∈ box n δ)
    (hy : y ∈ Set.Ioo 0 δ) : Fin.snoc x y ∈ box (n + 1) δ := by
  intro i
  induction i using Fin.lastCases with
  | last => simpa using hy
  | cast j => simpa using hx j

theorem tendsto_init :
    Tendsto (Fin.init : Point (n + 1) → Point n) (orthant (n + 1)) (orthant n) :=
  (orthant_basis n).tendsto_right_iff.mpr fun δ hδ =>
    eventually_orthant.2 ⟨δ, hδ, fun _ hx i => hx i.castSucc⟩

theorem tendsto_coord (i : Fin n) :
    Tendsto (fun x : Point n => x i) (orthant n) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun r hr => ?_, fun r hr => ?_⟩
  · exact (eventually_pos n).mono fun _ hx => hr.trans (hx i)
  · exact eventually_orthant.2 ⟨r, hr, fun _ hx => (hx i).2⟩

/-- Positive curves tending to zero are exactly those that eventually enter every box. -/
theorem tendsto_orthant_iff {S : Type*} {l : Filter S} {t : S → Point n} :
    Tendsto t l (orthant n) ↔
      (∀ᶠ s in l, ∀ i, 0 < t s i) ∧ Tendsto t l (𝓝 0) := by
  constructor
  · intro h
    exact ⟨h.eventually (eventually_pos n),
      tendsto_pi_nhds.mpr fun i => (tendsto_coord i).comp h⟩
  · rintro ⟨hp, ht⟩
    refine (orthant_basis n).tendsto_right_iff.mpr fun δ hδ => ?_
    have hlt : ∀ᶠ s in l, ∀ i, t s i < δ :=
      eventually_all.2 fun i => (tendsto_pi_nhds.mp ht i).eventually (gt_mem_nhds hδ)
    exact (hp.and hlt).mono fun _ h i => ⟨h.1 i, h.2 i⟩

noncomputable def monomial (x : Point n) (α : Exponent n) : ℝ :=
  ∏ i, x i ^ (α i : ℝ)

@[simp] theorem monomial_nil (x : Point 0) (α : Exponent 0) : monomial x α = 1 := by
  simp [monomial]

theorem monomial_pos {x : Point n} (hx : ∀ i, 0 < x i) (α : Exponent n) :
    0 < monomial x α :=
  Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hx i) _

theorem monomial_snoc (x : Point (n + 1)) (α : Exponent n) (a : ℝ≥0) :
    monomial x (Fin.snoc α a) =
      monomial (Fin.init x) α * x (Fin.last n) ^ (a : ℝ) := by
  simp only [monomial, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.init]

/-- Equation (4.47), in quotient form. The redundant one-coordinate bound follows
from convergence to the origin, so the condition starts at two coordinates. -/
def Separated {S : Type*} (l : Filter S) : {n : ℕ} → (S → Point n) → Prop
  | 0, _ => True
  | n + 1, t =>
    Separated l (fun s => Fin.init (t s)) ∧
      (0 < n → ∀ (δ : ℝ), 0 < δ → ∀ a : Exponent n,
        Tendsto (fun s => t s (Fin.last n) ^ δ / monomial (Fin.init (t s)) a) l (𝓝 0))

theorem Separated.tendsto_div {S : Type*} {l : Filter S} {t : S → Point (n + 1)}
    (hs : Separated l t) (ht : Tendsto t l (orthant (n + 1)))
    {δ : ℝ} (hδ : 0 < δ) (a : Exponent n) :
    Tendsto (fun s => t s (Fin.last n) ^ δ / monomial (Fin.init (t s)) a) l (𝓝 0) := by
  cases n with
  | zero =>
    simpa only [Function.comp_apply, Real.zero_rpow hδ.ne', monomial_nil, div_one] using
      ((tendsto_coord (Fin.last 0)).comp ht).rpow_const (Or.inr hδ.le)
  | succ n => exact hs.2 (Nat.succ_pos n) δ hδ a

theorem colex_snoc_lt {α β : Exponent n} {a b : ℝ≥0} (h : a < b) :
    toColex (Fin.snoc α a : Exponent (n + 1)) < toColex (Fin.snoc β b) := by
  refine ⟨Fin.last n, fun i hi => (not_lt_of_ge (Fin.le_last i) hi).elim, ?_⟩
  simpa using h

theorem colex_snoc_le {α β : Exponent n} (a : ℝ≥0) (h : toColex α ≤ toColex β) :
    toColex (Fin.snoc α a : Exponent (n + 1)) ≤ toColex (Fin.snoc β a) := by
  rcases h.eq_or_lt with h | ⟨i, hi, hlt⟩
  · rw [toColex.injective h]
  · apply le_of_lt
    refine ⟨i.castSucc, ?_, by simpa using hlt⟩
    intro j
    induction j using Fin.lastCases with
    | last => simp
    | cast k =>
      intro hk
      simpa using hi k hk

end Dulac.Algebra
