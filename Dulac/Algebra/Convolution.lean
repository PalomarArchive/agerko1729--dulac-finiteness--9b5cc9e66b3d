module

public import Dulac.Algebra.Terms
public import Dulac.Algebra.Fibres

@[expose] public section

/-!
# Multiplicativity of the expansion (Theorem 4.6)

A fixed coefficient is a finite convolution even for divergent
expansions. Both Banach-space extension and the Cauchy product
in the summand index preserve that convolution.
-/

noncomputable section

open Filter Topology
open scoped NNReal

namespace Dulac.Algebra

variable {n : ℕ} {A : Region n} {G : Grids n}

theorem phases_add (d : Point n) (α β : Exponent n) :
    phases d (α + β) = phases d α * phases d β := by
  simp [phases, phase, Recovery.power_add, Finset.prod_mul_distrib]

namespace ProductSer

variable (hG : ∀ i, Generated (G i))

private theorem continuous_product_left (g : ProductSer A G) :
    Continuous (fun f => product hG f g) :=
  (continuous_subtype_val.mul continuous_const).subtype_mk _

private theorem continuous_product_right (f : ProductSer A G) :
    Continuous (fun g => product hG f g) :=
  (continuous_const.mul continuous_subtype_val).subtype_mk _

private theorem convolution_terms (d : Point n) (α : Exponent n) (a b : Index G) (z w : ℂ) :
    full A G d α (product hG (term A a z) (term A b w)) =
      ∑ p ∈ pairs G α, full A G d p.1 (term A a z) * full A G d p.2 (term A b w) := by
  have hm : product hG (term A a z) (term A b w) = term A (indexAdd hG a b) (z * w) :=
    Subtype.ext (mul_term_val hG a b z w)
  have hz (p : Exponent n × Exponent n) (hp : p ≠ (a.val, b.val)) :
      full A G d p.1 (term A a z) * full A G d p.2 (term A b w) = 0 := by
    by_cases he : p.1 = a.val
    · have hn : p.2 ≠ b.val := fun h => hp (Prod.ext he h)
      simp [full_term, hn]
    · simp [full_term, he]
  rw [hm, full_term]
  by_cases he : a.val + b.val = α
  · have hp : (a.val, b.val) ∈ pairs G α := (mem_pairs G).mpr ⟨a.property, b.property, he⟩
    rw [Finset.sum_eq_single (a.val, b.val) (fun p _ he => hz p he) (fun h => (h hp).elim)]
    simp only [indexAdd, ← he, full_term, ↓reduceIte, phases_add]
    ring
  · rw [ite_eq_right (show α ≠ (indexAdd hG a b).val from Ne.symm he)]
    exact (Finset.sum_eq_zero fun p hp => hz p (fun e => he ((mem_pairs G).mp (e ▸ hp)).2.2)).symm

theorem full_product (d : Point n) (α : Exponent n) (f g : ProductSer A G) :
    full A G d α (product hG f g) =
      ∑ p ∈ pairs G α, full A G d p.1 f * full A G d p.2 g := by
  let P := fun f g : ProductSer A G => full A G d α (product hG f g) =
    ∑ p ∈ pairs G α, full A G d p.1 f * full A G d p.2 g
  refine term_induction (P := fun f => P f g) ?_ ?_ ?_ ?_ f
  · exact isClosed_eq ((full A G d α).continuous.comp (continuous_product_left hG g)) (by fun_prop)
  · have he : product hG 0 g = 0 := point_ext (by simp)
    simp [P, he]
  · intro u v hu hv
    have he : product hG (u + v) g = product hG u g + product hG v g := point_ext (by simp [add_mul])
    unfold P at *
    simp only [he, map_add, add_mul, Finset.sum_add_distrib, hu, hv]
  · intro a z
    refine term_induction (P := P (term A a z)) ?_ ?_ ?_ ?_ g
    · exact isClosed_eq ((full A G d α).continuous.comp (continuous_product_right hG _)) (by fun_prop)
    · have he : product hG (term A a z) 0 = 0 := point_ext (by simp)
      simp [P, he]
    · intro u v hu hv
      have he : product hG (term A a z) (u + v) =
          product hG (term A a z) u + product hG (term A a z) v := point_ext (by simp [mul_add])
      unfold P at *
      simp only [he, map_add, mul_add, Finset.sum_add_distrib, hu, hv]
    · exact fun b w => convolution_terms hG d α a b z w

end ProductSer

theorem Family.full_product {r : ℝ} (p q : Family A G r) (hG : ∀ i, Generated (G i))
    (d : Point n) (α : Exponent n) :
    (p.product q hG).full d α = ∑ a ∈ pairs G α, p.full d a.1 * q.full d a.2 := by
  have hh (a : Exponent n × Exponent n) := hasSum_sum_range_mul_of_summable_norm
    (p.summable_fullPart d a.1) (q.summable_fullPart d a.2)
  have h := hasSum_sum (s := pairs G α) (fun a _ => hh a)
  apply HasSum.tsum_eq
  refine h.congr_fun fun l => ?_
  change ProductSer.full _ _ d α (∑ i ∈ Finset.range (l + 1),
    ProductSer.product hG (p.toCore l i) (q.toCore l (l - i))) = _
  rw [map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [ProductSer.full_product]
  exact Finset.sum_congr rfl fun a _ => by
    rw [p.full_toCore _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), q.full_toCore _ _ (Nat.sub_le l i)]

theorem InChamber.expansion_mul {f g : Point n → ℂ} (hf : InChamber f) (hg : InChamber g)
    {D : ChamberData n} (hD : D.Represents₂ f g) (α : Exponent n) :
    (hf.mul hg).expansion α = ∑ p ∈ pairs D.grids α, hf.expansion p.1 * hg.expansion p.2 := by
  obtain ⟨A, r, p, q, hm, hp, hq⟩ := hD D.center D.center_mem
  have hd := hm.admissible D.center_mem p.wide
  have he : Region.values D.center (p.product q D.generated).value =ᶠ[orthant n] f * g := by
    filter_upwards [A.eventually_common hd, hp, hq] with x hx hy hz
    exact (p.value_product q D.generated hx).trans (congrArg₂ (· * ·) hy hz)
  rw [(hf.mul hg).expansion_eq (p.product q D.generated) hd he, hf.expansion_eq p hd hp, hg.expansion_eq q hd hq]
  exact p.full_product q D.generated _ _

end Dulac.Algebra
