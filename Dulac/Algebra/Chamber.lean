module

public import Dulac.Algebra.FamilyLeading
public import Dulac.Recovery.FiniteGrid

@[expose] public section

/-!
# Chamber germs, coefficients and leading values

Definition 4.16 uses an entire cube of directions. The winding
parameters, finite weights and grid generators are fixed across that
cube. Boundaries, angular margins and summation rates may vary.
We work with representatives on the orthant modulo eventual equality.
A product of finitely generated coordinate grids is itself a finitely
generated grid and allows enlargement of a non-rectangular grid.
-/

noncomputable section

open Filter Topology
open scoped NNReal

namespace Dulac.Algebra

variable {n : ℕ}

theorem Cutoffs.congr {f g : Point (n + 1) → ℂ} {c : Coeff n}
    (h : Cutoffs f c) (e : f =ᶠ[orthant (n + 1)] g) : Cutoffs g c := by
  intro b
  obtain ⟨s, hb, hs, hm, δ, hδ, C, hC⟩ := h b
  refine ⟨s, hb, hs, hm, δ, hδ, C, ?_⟩
  filter_upwards [hC, e] with x hx he
  rwa [← he]

theorem Expands.congr {f g : Point n → ℂ} {F : Exponent n → ℂ}
    (h : Expands f F) (e : f =ᶠ[orthant n] g) : Expands g F := by
  cases h with
  | nil h =>
    obtain ⟨x, hx⟩ := e.exists
    rw [Subsingleton.elim x 0] at hx
    exact .nil (hx.symm.trans h)
  | snoc c cut detect faces =>
    exact .snoc c (cut.congr e) (fun h => e.symm.trans (detect h)) faces

/-- A grid of nonnegative integral combinations of finitely many positive reals. -/
abbrev Generated := Recovery.Grid.FG

structure ChamberData (n : ℕ) where
  grids : Grids n
  generated : ∀ i, Generated (grids i)
  weights : Finset (Exponent n)
  κ : Point n
  κ_pos : ∀ i, 0 < κ i
  ε : ℝ
  ε_pos : 0 < ε
  angle_le : ∀ k ∈ weights, ε * ∑ i, (k i : ℝ) ≤ Real.pi / 2

namespace ChamberData

def Matches (D : ChamberData n) (A : Region n) : Prop :=
  A.weights = D.weights ∧ ∀ i, (A.core i).κ = D.κ i

def Represents (D : ChamberData n) (f : Point n → ℂ) : Prop :=
  ∀ d ∈ box n D.ε, ∃ (A : Region n) (r : ℝ) (p : Family A D.grids r),
    D.Matches A ∧ Region.values d p.value =ᶠ[orthant n] f

theorem Matches.admissible {D : ChamberData n} {A : Region n} (h : D.Matches A)
    {d : Point n} (hd : d ∈ box n D.ε) (hθ : Real.pi / 2 < A.θ) : A.admissible d :=
  A.admissible_of_box hd fun k hk => (D.angle_le k (h.1 ▸ hk)).trans_lt hθ

def center (D : ChamberData n) : Point n := fun _ => D.ε / 2

theorem center_mem (D : ChamberData n) : D.center ∈ box n D.ε :=
  fun _ => ⟨half_pos D.ε_pos, half_lt_self D.ε_pos⟩

def init (D : ChamberData (n + 1)) : ChamberData n where
  grids := Fin.init D.grids
  generated i := D.generated i.castSucc
  weights := D.weights.image Fin.init
  κ := Fin.init D.κ
  κ_pos i := D.κ_pos i.castSucc
  ε := D.ε
  ε_pos := D.ε_pos
  angle_le k hk := by
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hk
    refine (mul_le_mul_of_nonneg_left ?_ D.ε_pos.le).trans (D.angle_le l hl)
    rw [Fin.sum_univ_castSucc]
    exact le_add_of_nonneg_right (l (Fin.last n)).property

theorem Matches.init {D : ChamberData (n + 1)} {A : Region (n + 1)} (h : D.Matches A) :
    D.init.Matches A.init :=
  ⟨congrArg (Finset.image Fin.init) h.1, fun i => h.2 i.castSucc⟩

/-- The same projected chamber data work for *every* last-coordinate coefficient.
Different representatives of the input give the same coefficient germs. -/
theorem Represents.extract {D : ChamberData (n + 1)} {f : Point (n + 1) → ℂ}
    (h : D.Represents f) {c : Coeff n} (hc : Cutoffs f c) (a : ℝ≥0) :
    D.init.Represents (c a) := by
  intro d hd
  let e : Point (n + 1) := Fin.snoc d (D.ε / 2)
  have he : e ∈ box (n + 1) D.ε := snoc_mem_box hd ⟨half_pos D.ε_pos, half_lt_self D.ε_pos⟩
  obtain ⟨A, r, p, hm, hp⟩ := h e he
  obtain ⟨s, hs, hsr⟩ := exists_between p.grows
  obtain ⟨q, hq⟩ := p.exists_dirCoeff e a hs hsr
  refine ⟨A.init, s, q, hm.init, ?_⟩
  have hx := (p.cutoffs (hm.admissible he p.wide)).unique hc hp a
  change Region.values (Fin.init e) (p.dirCoeff e a) =ᶠ[orthant n] c a at hx
  rw [← hq, show Fin.init e = d from Fin.init_snoc _ _] at hx
  exact hx

end ChamberData

/-- A member of the chamber class on the positive orthant. -/
def InChamber (f : Point n → ℂ) : Prop := ∃ D : ChamberData n, D.Represents f

namespace InChamber

variable {f g : Point n → ℂ}

theorem congr (h : InChamber f) (he : f =ᶠ[orthant n] g) : InChamber g := by
  obtain ⟨D, hD⟩ := h
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨A, r, p, hm, hv⟩ := hD d hd
  exact ⟨A, r, p, hm, hv.trans he⟩

theorem exists_expansion (h : InChamber f) : ∃ F, Expands f F := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨A, r, p, hm, hv⟩ := hD D.center D.center_mem
  exact ⟨p.full D.center, (p.expands (hm.admissible D.center_mem p.wide)).congr hv⟩

/-- The expansion is independent of the representative and all auxiliary choices. -/
def expansion (h : InChamber f) : Exponent n → ℂ := h.exists_expansion.choose

theorem expands (h : InChamber f) : Expands f h.expansion := h.exists_expansion.choose_spec

theorem expansion_eq {A : Region n} {G : Grids n} {r : ℝ} (h : InChamber f)
    (p : Family A G r) {d : Point n} (hd : A.admissible d)
    (he : Region.values d p.value =ᶠ[orthant n] f) : h.expansion = p.full d :=
  h.expands.unique (p.expands hd) he.symm

theorem expansion_congr (h : InChamber f) (k : InChamber g) (he : f =ᶠ[orthant n] g) :
    h.expansion = k.expansion :=
  h.expands.unique k.expands he

theorem exists_cutoffs {f : Point (n + 1) → ℂ} (h : InChamber f) :
    ∃ c : Coeff n, Cutoffs f c ∧ ∀ a, ∃ k : InChamber (c a),
      ∀ α, h.expansion (Fin.snoc α a) = k.expansion α := by
  obtain ⟨D, hD⟩ := h
  have h : InChamber f := ⟨D, hD⟩
  cases h.expands with
  | snoc c cut _ faces =>
    refine ⟨c, cut, fun a => ?_⟩
    have k : InChamber (c a) := ⟨D.init, hD.extract cut a⟩
    exact ⟨k, congrFun ((faces a).unique k.expands .rfl)⟩

/-- Lemma 4.18(a). -/
theorem tendsto_constant (h : InChamber f) : Tendsto f (orthant n) (𝓝 (h.expansion 0)) :=
  h.expands.tendsto

/-- Lemma 4.18(b). The exponent and coefficient are fixed by the germ. -/
theorem leading (h : InChamber f) (hf : ¬ f =ᶠ[orthant n] 0) :
    ∃ α, h.expansion α ≠ 0 ∧ (∀ β, h.expansion β ≠ 0 → toColex α ≤ toColex β) ∧
      ∀ {S : Type*} {l : Filter S} {t : S → Point n}, Tendsto t l (orthant n) → Separated l t →
        Tendsto (fun s => f (t s) / (monomial (t s) α : ℂ)) l (𝓝 (h.expansion α)) :=
  h.expands.leading hf

/-- Lemma 4.18(c), including the converse. -/
theorem recovery (h : InChamber f) : f =ᶠ[orthant n] 0 ↔ ∀ α, h.expansion α = 0 :=
  h.expands.zero_iff

theorem trichotomy (h : InChamber f) {S : Type*} {l : Filter S} [l.NeBot] {t : S → Point n}
    (ht : Tendsto t l (orthant n)) (hs : Separated l t) (hr : ∀ᶠ s in l, (f (t s)).im = 0) :
    f =ᶠ[orthant n] 0 ∨ (∀ᶠ s in l, 0 < (f (t s)).re) ∨ (∀ᶠ s in l, (f (t s)).re < 0) :=
  h.expands.trichotomy ht hs hr

theorem zero_of_frequently (h : InChamber f) {S : Type*} {l : Filter S} {t : S → Point n}
    (ht : Tendsto t l (orthant n)) (hs : Separated l t) (hz : ∃ᶠ s in l, f (t s) = 0) :
    f =ᶠ[orthant n] 0 :=
  h.expands.zero_of_frequently ht hs hz

end InChamber
end Dulac.Algebra
