module

public import Dulac.Algebra.FamilyDivision

@[expose] public section

/-!
# Divided remainders and exact division of chamber germs

The conditions on the support refer to the recovered expansion. The
conclusion is membership of the actual pointwise quotient in the
chamber class. The equality coefficient is separated from the strict
tail before dividing (Corollary 4.7).
-/

noncomputable section

open Filter Topology
open scoped NNReal

namespace Dulac.Algebra

variable {n m : ℕ}

theorem monomial_single (x : Point n) (i : Fin n) (a : ℝ≥0) :
    monomial x (Pi.single i a) = x i ^ (a : ℝ) := by
  rw [monomial, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem InChamber.reindex {f : Point n → ℂ} (hf : InChamber f) (τ : Fin n → Fin m) :
    InChamber (fun x : Point m => f (x ∘ τ)) := by
  let M : Rows n m := fun i => Pi.single (τ i) 1
  have hm : ∀ i, ∃ j, 0 < M i j := fun i => ⟨τ i, by simp [M]⟩
  have h := hf.monomial M hm (c := fun _ => 1) (fun _ => zero_lt_one)
  have he : mapInput M (fun _ => 1) = fun x => x ∘ τ := by
    funext x i
    simp [mapInput, M, monomial_single]
  rw [he] at h
  exact h

theorem InChamber.ignore_last {f : Point n → ℂ} (hf : InChamber f) :
    InChamber (fun x : Point (n + 1) => f (Fin.init x)) :=
  hf.reindex Fin.castSucc

theorem phase_neg_mul (a d : ℝ) : phase a d * phase (-a) d = 1 := by
  simp [phase, ← Recovery.power_add]

theorem Region.division_κ_congr {A B : Region (n + 1)} (hAB : ∀ i, (A.core i).κ = (B.core i).κ)
    {r : ℝ≥0} {b : ℝ} (h : (r : ℝ) < b) (i : Fin (n + 1)) :
    ((A.division h).core i).κ = ((B.division h).core i).κ := by
  induction i using Fin.lastCases with
  | last => simp [divCore, hAB]
  | cast j => simp [hAB]

theorem trunc_congr {c d : Coeff n} (h : ∀ a, c a =ᶠ[orthant n] d a) (s : Finset ℝ≥0) :
    trunc c s =ᶠ[orthant (n + 1)] trunc d s := by
  have he := tendsto_init.eventually ((eventually_all_finset s).mpr fun a _ => h a)
  filter_upwards [he] with x hx
  exact Finset.sum_congr rfl fun a ha => congrArg _ (hx a ha)

/-- Physical exact division in the final variable. -/
def quotientLast (r : ℝ≥0) (f : Point (n + 1) → ℂ) (x : Point (n + 1)) : ℂ :=
  ((x (Fin.last n) ^ (-(r : ℝ)) : ℝ) : ℂ) * f x

/-- The actual physical remainder after division is a chamber germ. -/
theorem ChamberData.Represents.dividedTail {D : ChamberData (n + 1)}
    {f : Point (n + 1) → ℂ} (hf : D.Represents f) {c : Coeff n} (hc : Cutoffs f c)
    {r : ℝ≥0} {b : ℝ} (h : (r : ℝ) < b) :
    InChamber (quotientLast r (f - trunc c (ProductSer.lowNN (D.grids (Fin.last n)) b))) := by
  let i := Fin.last n
  let t := ProductSer.lowNN (D.grids i) b
  obtain ⟨H, hH, _, hshift⟩ := exists_shiftGrid D.grids D.generated r
  obtain ⟨A, s, p, hA, _⟩ := hf D.center D.center_mem
  let B := A.division h
  obtain ⟨η, hη, hl, hs⟩ := exists_direction_size B.weights D.ε_pos
  let E : ChamberData (n + 1) :=
    ⟨H, hH, B.weights, fun j => (B.core j).κ, fun j => (B.core j).pos, η, hη, hs⟩
  refine ⟨E, fun d hd => ?_⟩
  have hd' := box_mono hl hd
  obtain ⟨A', u, q, hA', hq⟩ := hf d hd'
  let B' := A'.division h
  have hm : E.Matches B' :=
    ⟨congrArg Region.divisionWeights (hA'.1.trans hA.1.symm),
      Region.division_κ_congr (fun j => (hA'.2 j).trans (hA.2 j).symm) h⟩
  have ha := hA'.admissible hd' q.wide
  obtain ⟨v, hv, hv'⟩ := exists_between q.grows
  obtain ⟨q', _, he⟩ := q.exists_dividedTail h hshift hv hv'
  have heq : trunc (q.coeffValues d) t =ᶠ[orthant (n + 1)] trunc c t :=
    trunc_congr ((q.cutoffs ha).unique hc hq) t
  refine ⟨B', v, q'.scale (phase r (d i)), hm, ?_⟩
  filter_upwards [eventually_pos _, B'.eventually_common (A'.division_admissible h ha), hq, heq]
    with x hx hT hq' ht'
  change q.value (Region.coords d x) = f x at hq'
  change (q'.scale _).value (Region.coords d x) = quotientLast r (f - trunc c t) x
  rw [q'.value_scale, he _ hT, power_coords _ _ _ _ (hx _), q.cutEval_trunc _ _ _ (hx _), hq', ht']
  unfold quotientLast
  rw [Pi.sub_apply, ← mul_assoc, mul_left_comm (phase _ _), phase_neg_mul, mul_one]

/-- Corollary 4.7, exact division in the last variable. -/
theorem InChamber.divide_last {f : Point (n + 1) → ℂ} (hf : InChamber f) (r : ℝ≥0)
    (hlo : ∀ α, α (Fin.last n) < r → hf.expansion α = 0) : InChamber (quotientLast r f) := by
  let D := hf.choose
  have hD : D.Represents f := hf.choose_spec
  let g := D.grids (Fin.last n)
  obtain ⟨b, hb, hgap⟩ := g.exists_gap r
  let t := ProductSer.lowNN g b
  obtain ⟨c, hc, he⟩ := hf.exists_cutoffs
  have hrem := hD.dividedTail hc hb
  obtain ⟨k, hk⟩ := he r
  have hz : ∀ a ∈ t, a ≠ r → c a =ᶠ[orthant n] 0 := by
    intro a ha hn
    obtain ⟨ha, hlt⟩ := ProductSer.mem_lowNN.mp ha
    have har : a < r := (lt_or_gt_of_ne hn).resolve_right fun e => hlt.not_ge (hgap _ ha e)
    obtain ⟨l, hl⟩ := he a
    refine l.recovery.mpr fun α => ?_
    rw [← hl]
    exact hlo _ (by simpa using har)
  have hmiss : r ∉ t → c r =ᶠ[orthant n] 0 := by
    intro h
    have ho : (r : ℝ) ∉ g.points := fun e => h (ProductSer.mem_lowNN.mpr ⟨e, hb⟩)
    obtain ⟨A, s, p, hA, hp⟩ := hD D.center D.center_mem
    have hu := (p.cutoffs (hA.admissible D.center_mem p.wide)).unique hc hp r
    rw [p.coeffValues_outside _ ho] at hu
    exact hu.symm
  have hevent : ∀ᶠ x in orthant n, (∀ a ∈ t, a ≠ r → c a x = 0) ∧ (r ∉ t → c r x = 0) := by
    apply Eventually.and
    · refine (eventually_all_finset t).mpr fun a ha => ?_
      by_cases e : a = r
      · exact Eventually.of_forall fun _ hn => (hn e).elim
      · exact (hz a ha e).mono fun _ hx _ => hx
    · by_cases e : r ∈ t
      · exact Eventually.of_forall fun _ hn => (hn e).elim
      · exact (hmiss e).mono fun _ hx _ => hx
  apply (hrem.add k.ignore_last).congr
  filter_upwards [eventually_pos _, tendsto_init.eventually hevent] with x hx ht
  have htr : trunc c t x = ((x (Fin.last n) ^ (r : ℝ) : ℝ) : ℂ) * c r (Fin.init x) := by
    unfold trunc
    exact Finset.sum_eq_single r (fun a ha hn => by rw [ht.1 a ha hn, mul_zero])
      (fun hn => by rw [ht.2 hn, mul_zero])
  have hp := (Real.rpow_pos_of_pos (hx (Fin.last n)) (r : ℝ)).ne'
  change quotientLast r (f - trunc c t) x + c r (Fin.init x) = quotientLast r f x
  simp only [quotientLast, Pi.sub_apply, htr, Real.rpow_neg (hx _).le, Complex.ofReal_inv,
    mul_sub, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp), one_mul, sub_add_cancel]

end Dulac.Algebra
