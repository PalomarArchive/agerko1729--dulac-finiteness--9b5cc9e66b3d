module

public import Dulac.Algebra.Chamber
public import Dulac.Algebra.Terms
public import Dulac.Recovery.Germ

@[expose] public section

/-!
# The pure-power closure on one winding core embeds in the chamber algebra

Changing the direction adds a bounded imaginary constant to the
logarithmic coordinate. Every monomial acquires a constant phase.
On a deeper core the translated function belongs to the product
closure, giving a family with a single nonzero summand.
-/

noncomputable section

open Set Filter Topology
open scoped NNReal BoundedContinuousFunction

namespace Dulac.Recovery.Ser
open Dulac.Algebra

variable {G : Grid} {d : Core}

def radial (Q : Ser G d ℂ) (x : Algebra.Point 1) : ℂ := value Q (-Real.log (x 0):ℝ)

private def powers (G : Grid) : Grids 1 := fun _ ↦ G

private def expt {a : ℝ} (ha : a ∈ G.points) : Algebra.Index (powers G) :=
  ⟨fun _ ↦ ⟨a,G.nonneg _ ha⟩,fun _ ↦ ha⟩

section Translate

variable {A : Region 1} {v : ℂ} (h : ∀ z ∈ A.base, z 0 + v ∈ d.domain)

private def shift : C(A.base,d.domain) := ⟨fun z ↦ ⟨z.val 0+v,h _ z.property⟩,
  (((continuous_apply 0).comp continuous_subtype_val).add continuous_const).subtype_mk _⟩

private def shifted (G : Grid) : Ser G d ℂ →L[ℂ] (A.base →ᵇ ℂ) :=
  (BoundedContinuousFunction.compContinuousCLM ℂ ℂ (shift h)).comp (Ser G d ℂ).subtypeL

private lemma shifted_term {a : ℝ} (ha : a ∈ G.points) (c : ℂ) :
    shifted h G (term ℂ d ha c) = (ProductSer.term A (expt ha) (power a v*c)).val := by
  ext z
  change point G d ℂ (shift h z) (term ℂ d ha c) =
    ProductSer.point A (powers G) z (ProductSer.term A (expt ha) (power a v*c))
  rw [point_term,ProductSer.point_term,liftPower,Fin.prod_univ_one]
  change power a (z.val 0+v)*c = (power a v*c)*power a (z.val 0)
  unfold power
  rw [mul_add,Complex.exp_add]
  ring

private def shiftSer (G : Grid) : Ser G d ℂ →L[ℂ] ProductSer A (powers G) :=
  (shifted h G).codRestrict _ fun Q ↦ by
    have hc : IsClosed (ProductSer A (powers G) : Set (A.base →ᵇ ℂ)) := isClosed_closure
    refine term_induction (P := fun Q ↦ shifted h G Q ∈ ProductSer A (powers G))
      (hc.preimage (shifted h G).continuous) (by simp) ?_ ?_ Q
    · intro f g hf hg; rw [map_add]; exact (ProductSer _ _).add_mem hf hg
    · intro a ha c
      rw [shifted_term]
      exact (ProductSer.term A (expt ha) _).property

private lemma shiftSer_term {a : ℝ} (ha : a ∈ G.points) (c : ℂ) :
    shiftSer h G (term ℂ d ha c) = ProductSer.term A (expt ha) (power a v*c) :=
  Subtype.ext (shifted_term h ha c)

private def shiftPiece (Q : Ser G d ℂ) (l : ℕ) : Piece (A.summand l) (A.deep l) (powers G) where
  f z := value Q (z 0 + v)
  analytic := by
    intro γ t hγ ht
    exact ((holomorphic Q).analyticOnNhd d.isOpen_domain _ (h _ ht.1)).comp_of_eq
      ((analyticAt_pi_iff.mp hγ 0).add analyticAt_const) rfl
  bound := ‖Q‖
  norm_le z hz := by rw [value_eq (h _ hz.1)]; exact Q.val.norm_coe_le_norm _
  restriction := shiftSer (A := A.deep l) (fun z hz ↦ h z (A.productCore_subset_base l hz)) G Q
  onCore z := by
    rw [value_eq (h _ (A.productCore_subset_base l z.property))]
    rfl

private def shiftFamily (hw : Real.pi / 2 < A.θ) (Q : Ser G d ℂ) : Family A (powers G) 2 where
  wide := hw
  grows := by norm_num
  term l := (shiftPiece h Q l).scale (if l = 0 then 1 else 0)
  summable := (hasSum_single 0 (fun l hl ↦ by simp [hl,Piece.scale])).summable

private lemma value_shiftFamily (hw : Real.pi / 2 < A.θ) (Q : Ser G d ℂ) (z : CPoint 1) :
    (shiftFamily h hw Q).value z = value Q (z 0 + v) := by
  change (∑' l : ℕ, (if l = 0 then 1 else 0) * value Q (z 0+v)) = _
  simp [ite_mul]

end Translate

private def region (d : Core) : Region 1 := ⟨fun _ ↦ d,∅,Real.pi,Real.pi_pos⟩

private lemma wide (d : Core) : Real.pi / 2 < (region d).θ := half_lt_self Real.pi_pos

theorem inChamber (Q : Ser G d ℂ) (hg : G.FG) : InChamber (radial Q) := by
  let D : ChamberData 1 :=
    ⟨powers G,fun _ ↦ hg,∅,fun _ ↦ d.κ,fun _ ↦ d.pos,1,zero_lt_one,by simp⟩
  refine ⟨D,?_⟩
  intro b _
  let v : ℂ := ⟨0,-b 0⟩
  obtain ⟨L,hL⟩ := d.translate ‖v‖
  let e := d.deepen L
  let A := region e
  have he : ∀ z ∈ A.base, z 0 + v ∈ d.domain := fun z hz ↦
    hL e (le_max_right _ _) le_rfl _ (hz 0) v le_rfl
  refine ⟨A,2,shiftFamily he (wide e) Q,⟨rfl,fun _ ↦ rfl⟩,?_⟩
  exact Eventually.of_forall fun x ↦ by
    unfold Region.values
    rw [value_shiftFamily]
    unfold radial
    congr 1
    apply Complex.ext <;> simp [Region.coords,v]

private lemma shiftSer_full {A : Region 1} (h : ∀ z ∈ A.base, z 0 + 0 ∈ d.domain)
    (Q : Ser G d ℂ) (α : Exponent 1) :
    ProductSer.full A (powers G) 0 α (shiftSer h G Q) = coeff G d ℂ (α 0) Q := by
  let L := (ProductSer.full A (powers G) 0 α).comp (shiftSer h G)
  let M := coeff G d ℂ (α 0)
  change L Q = M Q
  refine term_induction (P := fun f ↦ L f = M f) (isClosed_eq L.continuous M.continuous)
    (by simp) (by intros; simp_all) ?_ Q
  intro a ha c
  change ProductSer.full A (powers G) 0 α (shiftSer h G (term ℂ d ha c)) =
    coeff G d ℂ (α 0) (term ℂ d ha c)
  have he : α = (expt ha).val ↔ (α 0:ℝ) = a := by
    constructor
    · rintro rfl; rfl
    · intro h
      funext i
      rw [show i = 0 from Subsingleton.elim _ _]
      exact Subtype.ext h
  simp [shiftSer_term,ProductSer.full_term,he,phases,phase,power]

/-- Embedding preserves each recovered coefficient. -/
theorem radial_expansion (Q : Ser G d ℂ) (h : InChamber (radial Q)) (α : Exponent 1) :
    h.expansion α = coeff G d ℂ (α 0) Q := by
  let A := region d
  have he : ∀ z ∈ A.base, z 0 + 0 ∈ d.domain := by intro z hz; rw [add_zero]; exact hz 0
  let p := shiftFamily he (wide d) Q
  have hv : Region.values 0 p.value =ᶠ[orthant 1] radial Q := Eventually.of_forall fun x ↦ by
    unfold Region.values p
    rw [value_shiftFamily,add_zero]
    rfl
  have hw : A.admissible 0 := by simp [Region.admissible,A,region]
  rw [h.expansion_eq p hw hv,Family.full]
  have hi (l : ℕ) : p.fullPart 0 α l = if l = 0 then coeff G d ℂ (α 0) Q else 0 := by
    change ProductSer.full (A.deep l) (powers G) 0 α
      ((if l = 0 then (1:ℂ) else 0) • shiftSer _ G Q) = _
    rw [map_smul,shiftSer_full]
    by_cases hl : l = 0 <;> simp [hl]
  simp [hi]

end Dulac.Recovery.Ser
