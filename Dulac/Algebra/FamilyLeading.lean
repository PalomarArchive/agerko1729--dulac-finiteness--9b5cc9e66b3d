module

public import Dulac.Algebra.FamilyCoeffs
public import Dulac.Algebra.FamilySlice
public import Dulac.Recovery.Quasianalytic

@[expose] public section

/-!
# Quasianalyticity and the sign of a weighted sum

Theorem 4.6 and Lemma 4.18 on common angular domains. A single
admissible direction suffices. Extraction gives a presentation in one
fewer variable at any smaller admissible summation rate. Recovery on
the centred real polyray then propagates to the full common region.
-/

noncomputable section

open Filter Topology
open scoped NNReal

namespace Dulac.Algebra.Family

variable {n : ℕ} {A : Region n} {G : Grids n} {r : ℝ} (p : Family A G r)

theorem sliceRecovery {A : Region (n + 1)} {G : Grids (n + 1)}
    (p : Family A G r) (d : Point (n + 1)) :
    A.SliceRecovery p.value (p.dirCoeff d) := by
  intro x hx hc
  let i := Fin.last n
  have hx' := Region.ray_init hx
  have hz : ∀ a, (p.slice hx').coeff a = 0 := by
    intro a
    rw [p.slice_coeff]
    by_cases ha : a ∈ (G i).points
    · let b : ℝ≥0 := ⟨a, (G i).nonneg a ha⟩
      have he : phase a (d i) * p.coeff a (ofR (Fin.init x)) = 0 := hc b
      exact (mul_eq_zero.mp he).resolve_left (phase_ne_zero _ _)
    · rw [p.coeff_outside ha]; rfl
  have hv := (p.slice hx').recovery hz (p.weights.real_mem_common (hx i))
  rw [p.slice_value] at hv
  change p.value (Fin.snoc (Fin.init (ofR x)) (ofR x (Fin.last n))) = 0 at hv
  rwa [Fin.snoc_init_self] at hv

/-- The recursive input in Lemma 4.18 holds for the full class (4.9). -/
theorem expands {d : Point n} (hd : A.admissible d) :
    Expands (Region.values d p.value) (p.full d) := by
  induction n generalizing r with
  | zero => exact .nil (p.full_nil d 0 0).symm
  | succ n ih =>
    refine (p.sliceRecovery d).expands hd p.analytic (p.analytic_dirCoeff d) (p.cutoffs hd) ?_
    intro a
    obtain ⟨r', h₁, h₂⟩ := exists_between p.grows
    obtain ⟨q, hq, he⟩ := p.full_extract d a h₁ h₂
    have h := ih q (Region.admissible_init hd)
    rw [hq, ← funext he] at h
    exact h

/-- Zero recovered coefficients force zero on the entire common domain. -/
theorem recovery {d : Point n} (hd : A.admissible d) :
    Set.EqOn p.value 0 A.common ↔ ∀ α, p.full d α = 0 :=
  (Region.eqOn_zero_iff_values hd p.analytic).trans (p.expands hd).zero_iff

/-- Lemma 4.18(a). -/
theorem tendsto_constant {d : Point n} (hd : A.admissible d) :
    Tendsto (Region.values d p.value) (orthant n) (𝓝 (p.full d 0)) :=
  (p.expands hd).tendsto

/-- The least nonzero coefficient governs *every* separated graph. -/
theorem leading {d : Point n} (hd : A.admissible d) (hp : ¬ Set.EqOn p.value 0 A.common) :
    ∃ α, p.full d α ≠ 0 ∧ (∀ β, p.full d β ≠ 0 → toColex α ≤ toColex β) ∧
      ∀ {S : Type*} {l : Filter S} {t : S → Point n}, Tendsto t l (orthant n) → Separated l t →
        Tendsto (fun s => Region.values d p.value (t s) / (monomial (t s) α : ℂ)) l (𝓝 (p.full d α)) :=
  (p.expands hd).leading (fun h => hp ((Region.eqOn_zero_iff_values hd p.analytic).mpr h))

/-- Lemma 4.18(b), eventual strict sign for a physically real restriction. -/
theorem trichotomy {d : Point n} (hd : A.admissible d)
    {S : Type*} {l : Filter S} [l.NeBot] {t : S → Point n}
    (ht : Tendsto t l (orthant n)) (hs : Separated l t)
    (hr : ∀ᶠ s in l, (Region.values d p.value (t s)).im = 0) :
    Set.EqOn p.value 0 A.common ∨
      (∀ᶠ s in l, 0 < (Region.values d p.value (t s)).re) ∨
      (∀ᶠ s in l, (Region.values d p.value (t s)).re < 0) :=
  ((p.expands hd).trichotomy ht hs hr).imp_left (Region.eqOn_zero_iff_values hd p.analytic).mpr

theorem eqOn_zero_of_frequently {d : Point n} (hd : A.admissible d)
    {S : Type*} {l : Filter S} {t : S → Point n}
    (ht : Tendsto t l (orthant n)) (hs : Separated l t)
    (hz : ∃ᶠ s in l, Region.values d p.value (t s) = 0) : Set.EqOn p.value 0 A.common :=
  (Region.eqOn_zero_iff_values hd p.analytic).mpr ((p.expands hd).zero_of_frequently ht hs hz)

end Dulac.Algebra.Family
