module

public import Dulac.Algebra.ProductCutoffs

@[expose] public section

/-!
# Recovery and leading values for the pure product closure

For this subspace of the chamber algebra, (C2), the estimates needed
from (C3), and Lemma 4.18 follow from the one-variable maximum principle.
There is no hypothesis of recovery or existence of an expansion.
-/

noncomputable section

open Filter Topology
open scoped NNReal

namespace Dulac.Algebra.ProductSer

variable {n : ℕ}

def origin (A : Region 0) : A.base := ⟨0, fun i => Fin.elim0 i⟩

/-- Each full coefficient is a continuous linear functional, in the
physical (unrotated) coordinates. -/
def full : {n : ℕ} → (A : Region n) → (G : Grids n) → Point n →
    Exponent n → (ProductSer A G →L[ℂ] ℂ)
  | 0, A, G, _, _ => point A G (origin A)
  | n + 1, A, G, d, α =>
    (full A.init (Fin.init G) (Fin.init d) (Fin.init α)).comp (dirCoeff A G d (α (Fin.last n)))

@[simp] theorem full_snoc (A : Region (n + 1)) (G : Grids (n + 1)) (d : Point (n + 1))
    (α : Exponent n) (a : ℝ≥0) (f : ProductSer A G) :
    full A G d (Fin.snoc α a) f =
      full A.init (Fin.init G) (Fin.init d) α (dirCoeff A G d a f) := by
  simp only [full, Fin.init_snoc, Fin.snoc_last, ContinuousLinearMap.comp_apply]

private theorem values_nil (A : Region 0) (G : Grids 0) (d x : Point 0) (f : ProductSer A G) :
    values d f x = point A G (origin A) f := by
  rw [values_of_mem d x f (fun i => Fin.elim0 i)]
  congr 2
  exact Subsingleton.elim _ _

theorem eq_zero_of_dirCoeff (A : Region (n + 1)) (G : Grids (n + 1))
    (d : Point (n + 1)) {f : ProductSer A G} (h : ∀ a, dirCoeff A G d a f = 0) : f = 0 := by
  apply eq_zero_of_coeff A G
  intro a ha
  let t : ℝ≥0 := ⟨a, (G (Fin.last n)).nonneg a ha⟩
  have ht : phase a (d (Fin.last n)) • coeff A G a f = 0 := h t
  exact (smul_eq_zero.mp ht).resolve_left (phase_ne_zero _ _)

/-- Agreement with zero on an orthant box forces equality to zero on the
entire product. The argument uses cutoffs and injectivity on a single
winding core in each variable, without an analyticity hypothesis. -/
theorem eq_zero_of_values {A : Region n} {G : Grids n} (d : Point n) {f : ProductSer A G}
    (h : values d f =ᶠ[orthant n] 0) : f = 0 := by
  induction n with
  | zero =>
    obtain ⟨x, hx⟩ := h.exists
    rw [values_nil] at hx
    apply point_ext
    intro T
    rw [Subsingleton.elim T (origin A), map_zero]
    exact hx
  | succ n ih =>
    apply eq_zero_of_dirCoeff A G d
    intro a
    exact ih (Fin.init d) ((cutoffs d f).zero_coeff h a)

/-- An unconditional instance of the recursive expansion properties. -/
theorem expands {A : Region n} {G : Grids n} (d : Point n) (f : ProductSer A G) :
    Expands (values d f) (fun α => full A G d α f) := by
  induction n with
  | zero => exact .nil (values_nil A G d 0 f)
  | succ n ih =>
    refine .snoc (coeffValues d f) (cutoffs d f) ?_ ?_
    · intro h
      have he : f = 0 := eq_zero_of_dirCoeff A G d fun a => eq_zero_of_values (Fin.init d) (h a)
      rw [he, values_zero]
    · intro a
      simpa only [full_snoc, coeffValues] using ih (Fin.init d) (dirCoeff A G d a f)

/-- Theorem 4.6, injectivity on the pure product-core closure. -/
theorem full_ext {A : Region n} {G : Grids n} (d : Point n) {f g : ProductSer A G}
    (he : ∀ α, full A G d α f = full A G d α g) : f = g := by
  apply sub_eq_zero.mp
  apply eq_zero_of_values d
  apply (expands d (f - g)).zero_iff.mpr
  intro α
  rw [map_sub, he, sub_self]

/-- Lemma 4.18(b) for a nonzero member of the pure product-core closure. -/
theorem leading {A : Region n} {G : Grids n} (d : Point n) {f : ProductSer A G} (hf : f ≠ 0) :
    ∃ α, full A G d α f ≠ 0 ∧ (∀ β, full A G d β f ≠ 0 → toColex α ≤ toColex β) ∧
      ∀ {S : Type*} {l : Filter S} {t : S → Point n}, Tendsto t l (orthant n) → Separated l t →
        Tendsto (fun s => values d f (t s) / (monomial (t s) α : ℂ)) l (𝓝 (full A G d α f)) :=
  (expands d f).leading (fun h => hf (eq_zero_of_values d h))

theorem trichotomy {A : Region n} {G : Grids n} (d : Point n) (f : ProductSer A G)
    {S : Type*} {l : Filter S} [l.NeBot] {t : S → Point n}
    (ht : Tendsto t l (orthant n)) (hs : Separated l t) (hr : ∀ᶠ s in l, (values d f (t s)).im = 0) :
    f = 0 ∨ (∀ᶠ s in l, 0 < (values d f (t s)).re) ∨ (∀ᶠ s in l, (values d f (t s)).re < 0) :=
  ((expands d f).trichotomy ht hs hr).imp_left (eq_zero_of_values d)

theorem eq_zero_of_frequently {A : Region n} {G : Grids n} (d : Point n) {f : ProductSer A G}
    {S : Type*} {l : Filter S} {t : S → Point n}
    (ht : Tendsto t l (orthant n)) (hs : Separated l t)
    (hz : ∃ᶠ s in l, values d f (t s) = 0) : f = 0 :=
  eq_zero_of_values d ((expands d f).zero_of_frequently ht hs hz)

end Dulac.Algebra.ProductSer
