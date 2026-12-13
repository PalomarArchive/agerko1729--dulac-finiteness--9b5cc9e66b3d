module

public import Dulac.Algebra.Convolution

@[expose] public section

/-!
# Collection of colliding exponents (4.31)

Only the finite fibres are summed. The coefficients stay complex
throughout the calculation.
-/

noncomputable section

open Filter Topology
open scoped NNReal

namespace Dulac.Algebra

variable {m n : ℕ} (M : Rows m n) (hm : ∀ i, ∃ j, 0 < M i j)
  {G : Grids m} {H : Grids n} (hg : MapsGrid M G H)

theorem phases_transfer (d : Point n) (α : Exponent m) :
    phases d (transfer M α) = phases (mapDir M d) α := by
  let y := fun j => (d j : ℂ) * Complex.I
  have he : pull M 0 y = fun i => (mapDir M d i : ℂ) * Complex.I := by
    funext i
    apply Complex.ext
    · simp [pull, linearSum_re, mass, re, y]
    · simp [pull, linearSum_im, mass, im, y, mapDir]
  have h := liftPower_pull M α 0 y
  rw [he] at h
  simpa [mass, liftPower, y, phases, phase] using h.symm

theorem exp_shift {c : Point m} (hc : ∀ i, 0 < c i) (α : Exponent m) :
    Complex.exp (-(mass α (shift c) : ℂ)) = (monomial c α : ℂ) := by
  rw [monomial_exp hc, Complex.ofReal_exp]
  simp [shift, mass, mul_neg]

namespace ProductSer

variable {A : Region m} {B : Region n}

private theorem collect_term (b : Point m) (h : Set.MapsTo (pull M b) B.base A.base)
    (d : Point n) (β : Exponent n) (α : Index G) (z : ℂ) :
    full B H d β ((monomialMap M b hg).onCore h (term A α z)) =
      ∑ a ∈ fibre M hm G β, Complex.exp (-(mass a b : ℂ)) *
        full A G (mapDir M d) a (term A α z) := by
  have he := (monomialMap M b hg).onCore_term h α z
  rw [he, full_term]
  change (if β = transfer M α.val then phases d β * (z * Complex.exp (-(mass α.val b : ℂ)))
    else 0) = _
  by_cases hβ : β = transfer M α.val
  · have ha := (mem_fibre M hm G).mpr ⟨α.property, hβ.symm⟩
    rw [ite_eq_left hβ, Finset.sum_eq_single α.val
      (fun a _ hn => by rw [full_term, ite_eq_right hn, mul_zero]) (fun h => (h ha).elim),
      full_term, ite_eq_left rfl, hβ, phases_transfer]
    ring
  · rw [ite_eq_right hβ]
    symm
    refine Finset.sum_eq_zero fun a ha => ?_
    have hn : a ≠ α.val := fun h => hβ ((mem_fibre M hm G).mp (h ▸ ha)).2.symm
    rw [full_term, ite_eq_right hn, mul_zero]

theorem collect (b : Point m) (h : Set.MapsTo (pull M b) B.base A.base)
    (d : Point n) (β : Exponent n) (f : ProductSer A G) :
    full B H d β ((monomialMap M b hg).onCore h f) =
      ∑ a ∈ fibre M hm G β, Complex.exp (-(mass a b : ℂ)) * full A G (mapDir M d) a f := by
  refine term_induction (P := fun f => full B H d β ((monomialMap M b hg).onCore h f) =
    ∑ a ∈ fibre M hm G β, Complex.exp (-(mass a b : ℂ)) * full A G (mapDir M d) a f)
    (isClosed_eq (by fun_prop) (by fun_prop)) (by simp) ?_ (collect_term M hm hg b h d β) f
  intro f g hf hh
  simp only [map_add, mul_add, Finset.sum_add_distrib, hf, hh]

end ProductSer

theorem Family.collect {A : Region m} {r : ℝ} (p : Family A G r) (b : Point m)
    (d : Point n) (β : Exponent n) :
    (p.monomial M hm b hg).full d β =
      ∑ a ∈ fibre M hm G β, Complex.exp (-(mass a b : ℂ)) * p.full (mapDir M d) a := by
  have hs := hasSum_sum (s := fibre M hm G β) fun a _ =>
    (p.summable_fullPart (mapDir M d) a).of_norm.hasSum.mul_left (Complex.exp (-(mass a b : ℂ)))
  apply HasSum.tsum_eq
  refine hs.congr_fun fun l => ?_
  exact ProductSer.collect M hm hg (A := A.deep l) (B := (A.target M b).deep l) b
    ((A.target_compatible M b hm).productCore l) d β (p.term l).restriction

/-- Proposition 4.9 for the direction-independent expansion of a chamber germ. -/
theorem InChamber.collect {f : Point m → ℂ} (hf : InChamber f) {D : ChamberData m}
    (hD : D.Represents f) {c : Point m} (hc : ∀ i, 0 < c i) (β : Exponent n) :
    (hf.monomial M hm hc).expansion β =
      ∑ a ∈ fibre M hm D.grids β, (Dulac.Algebra.monomial c a : ℂ) * hf.expansion a := by
  obtain ⟨H, hH, hg⟩ := exists_mapsGrid M D.grids D.generated
  obtain ⟨A, r, p, hA, _⟩ := hD D.center D.center_mem
  have he : ∀ᶠ d in orthant n, mapDir M d ∈ box m D.ε :=
    (tendsto_mapDir M hm).eventually <| eventually_orthant.mpr ⟨_, D.ε_pos, fun _ h => h⟩
  obtain ⟨ε, hε, he⟩ := eventually_orthant.mp he
  obtain ⟨η, hη, hle, hs⟩ := exists_direction_size (A.targetWeights M) hε
  let d : Point n := fun _ => η / 2
  have hd : d ∈ box n η := fun _ => ⟨half_pos hη, half_lt_self hη⟩
  have hx := he d (box_mono hle hd)
  obtain ⟨B, s, q, hB, hq⟩ := hD (mapDir M d) hx
  let Q := q.monomial M hm (shift c) hg
  have hQ : (B.target M (shift c)).admissible d := by
    refine Region.admissible_of_box _ hd fun k hk => ?_
    have hW := Region.targetWeights_congr M (hB.1.trans hA.1.symm)
    exact (hs k (hW ▸ hk)).trans_lt q.wide
  have heq : Region.values d Q.value =ᶠ[orthant n] f ∘ mapInput M c := by
    filter_upwards [eventually_pos _, (tendsto_mapInput M hm hc).eventually hq] with x hp hv
    change q.value (pull M (shift c) (Region.coords d x)) = f (mapInput M c x)
    rw [pull_coords M hc d hp]
    exact hv
  rw [(hf.monomial M hm hc).expansion_eq Q hQ heq, hf.expansion_eq q (hB.admissible hx q.wide) hq]
  simpa only [Q, exp_shift hc] using q.collect M hm hg (shift c) d β

theorem InChamber.zero_of_collect {f : Point m → ℂ} (hf : InChamber f) {D : ChamberData m}
    (hD : D.Represents f) {c : Point m} (hc : ∀ i, 0 < c i)
    (hz : ∀ β, ∑ a ∈ fibre M hm D.grids β, (Dulac.Algebra.monomial c a : ℂ) * hf.expansion a = 0) :
    f ∘ mapInput M c =ᶠ[orthant n] 0 :=
  (hf.monomial M hm hc).recovery.mpr fun β => (hf.collect M hm hD hc β).trans (hz β)

end Dulac.Algebra
