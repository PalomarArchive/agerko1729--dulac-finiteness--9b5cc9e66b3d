module

public import Dulac.Algebra.FamilyCutoffs
public import Dulac.Algebra.ProductLeading

@[expose] public section

/-!
# Coefficients of a weighted presentation

The full coefficients are sums of the actual product-core coefficients,
including the direction phases. Sums converge absolutely and successive
extractions give the same coefficients. Independence of presentations
and directions uses only the cutoff estimates.
-/

noncomputable section

open Filter Topology
open scoped NNReal

namespace Dulac.Algebra

variable {n : ℕ}

namespace Piece

private theorem full_snoc_of_extraction {U : Set (CPoint (n + 1))} {V : Set (CPoint n)}
    {B : Region (n + 1)} {C : Region n} {G : Grids (n + 1)} (p : Piece U B G)
    (h : Cylinder B U V) (he : B.init = C) (q : Piece V C (Fin.init G))
    (d : Point (n + 1)) (a : ℝ≥0)
    (hq : q.f = fun x => phase a (d (Fin.last n)) * p.coeff h a x) (α : Exponent n) :
    ProductSer.full B G d (Fin.snoc α a) p.restriction =
      ProductSer.full C (Fin.init G) (Fin.init d) α q.restriction := by
  subst C
  rw [ProductSer.full_snoc]
  congr 1
  apply ProductSer.point_ext
  intro S
  rw [ProductSer.dirCoeff, smul_apply, map_smul, smul_eq_mul, ← q.onCore, hq, ← p.coeff_onCore h]

end Piece

namespace Family

variable {A : Region n} {G : Grids n} {r : ℝ} (p : Family A G r)

def fullPart (d : Point n) (α : Exponent n) (l : ℕ) : ℂ :=
  ProductSer.full (A.deep l) G d α (p.term l).restriction

def full (d : Point n) (α : Exponent n) : ℂ :=
  ∑' l, p.fullPart d α l

theorem fullPart_nil {A : Region 0} {G : Grids 0} (p : Family A G r)
    (d : Point 0) (α : Exponent 0) (l : ℕ) (T : CPoint 0) :
    p.fullPart d α l = (p.term l).f T := by
  have hT : T ∈ (A.deep l).base := fun i => Fin.elim0 i
  rw [fullPart, ProductSer.full, (p.term l).onCore ⟨T, hT⟩]
  congr 2
  exact Subsingleton.elim _ _

theorem full_nil {A : Region 0} {G : Grids 0} (p : Family A G r)
    (d : Point 0) (α : Exponent 0) (x : Point 0) :
    p.full d α = Region.values d p.value x :=
  tsum_congr fun l => p.fullPart_nil d α l _

/-- (4.12) with the coefficient phase converted, and commutation
of the full expansion with extraction, term by term. -/
theorem extract {A : Region (n + 1)} {G : Grids (n + 1)} (p : Family A G r)
    (d : Point (n + 1)) (a : ℝ≥0) {r' : ℝ} (hr' : 1 < r') (hr : r' < r) :
    ∃ q : Family A.init (Fin.init G) r', q.value = p.dirCoeff d a ∧
      ∀ α l, p.fullPart d (Fin.snoc α a) l = q.fullPart (Fin.init d) α l := by
  obtain ⟨q, ht, hq⟩ := p.exists_coeff a hr' hr
  let z := phase a (d (Fin.last n))
  refine ⟨q.scale z, funext fun x => ?_, fun α l => ?_⟩
  · rw [value_scale, hq]; rfl
  · refine Piece.full_snoc_of_extraction (p.term l) (A.extraction_domain l) (A.deep_init l)
      ((q.scale z).term l) d a ?_ α
    change (fun x => z * (q.term l).f x) = _
    rw [ht]
    rfl

theorem summable_fullPart (d : Point n) (α : Exponent n) : Summable (fun l => ‖p.fullPart d α l‖) := by
  induction n generalizing r with
  | zero =>
    have ht : ofR (0 : Point 0) ∈ A.common := A.real_mem fun i => Fin.elim0 i
    simpa only [fullPart_nil _ _ _ _ (ofR 0)] using p.summable_norm ht
  | succ n ih =>
    obtain ⟨r', h₁, h₂⟩ := exists_between p.grows
    obtain ⟨q, _, hq⟩ := p.extract d (α (Fin.last n)) h₁ h₂
    have he l : p.fullPart d α l = q.fullPart (Fin.init d) (Fin.init α) l := by
      simpa only [Fin.snoc_init_self] using hq (Fin.init α) l
    simp only [he]
    exact ih q _ _

theorem full_extract {A : Region (n + 1)} {G : Grids (n + 1)} (p : Family A G r)
    (d : Point (n + 1)) (a : ℝ≥0) {r' : ℝ} (hr' : 1 < r') (hr : r' < r) :
    ∃ q : Family A.init (Fin.init G) r', q.value = p.dirCoeff d a ∧
      ∀ α, p.full d (Fin.snoc α a) = q.full (Fin.init d) α := by
  obtain ⟨q, hq, h⟩ := p.extract d a hr' hr
  exact ⟨q, hq, fun α => tsum_congr (h α)⟩

/-- Agreement on any unrotated orthant box implies equality of all
coefficients, even when the directions, grids and other data differ. -/
theorem full_unique {B : Region n} {H : Grids n} {s : ℝ} (q : Family B H s)
    {d e : Point n} (hd : A.admissible d) (he : B.admissible e)
    (h : Region.values d p.value =ᶠ[orthant n] Region.values e q.value) : p.full d = q.full e := by
  induction n generalizing r s with
  | zero =>
    obtain ⟨x, hx⟩ := h.exists
    funext α
    exact (p.full_nil d α x).trans (hx.trans (q.full_nil e α x).symm)
  | succ n ih =>
    obtain ⟨r', h₁, h₂⟩ := exists_between p.grows
    obtain ⟨s', h₃, h₄⟩ := exists_between q.grows
    funext α
    let a := α (Fin.last n)
    obtain ⟨u, hu, hu'⟩ := p.full_extract d a h₁ h₂
    obtain ⟨v, hv, hv'⟩ := q.full_extract e a h₃ h₄
    have huv : Region.values (Fin.init d) u.value =ᶠ[orthant n] Region.values (Fin.init e) v.value := by
      rw [hu, hv]
      exact (p.cutoffs hd).unique (q.cutoffs he) h a
    have hfull := ih u v (Region.admissible_init hd) (Region.admissible_init he) huv
    have hh := (hu' (Fin.init α)).trans ((congrFun hfull _).trans (hv' (Fin.init α)).symm)
    simpa only [a, Fin.snoc_init_self] using hh

end Family
end Dulac.Algebra
