module

public import Dulac.Algebra.Restriction

@[expose] public section

/-!
# Linear operations and injectivity on chamber germs

The difference of two weighted presentations on common chamber data
is again a presentation, with the expected full coefficients. Thus
recovery applies to pairs even when their initial data differ.
-/

noncomputable section

open Filter Topology
open scoped NNReal

namespace Dulac.Algebra

variable {n : ℕ}

namespace Piece

variable {U : Set (CPoint n)} {B : Region n} {G : Grids n}

def plus (p q : Piece U B G) : Piece U B G where
  f := p.f + q.f
  analytic := fun hγ ht => (p.analytic hγ ht).add (q.analytic hγ ht)
  bound := p.bound + q.bound
  norm_le _ hx := (norm_add_le _ _).trans (add_le_add (p.norm_le _ hx) (q.norm_le _ hx))
  restriction := p.restriction + q.restriction
  onCore T := by simp only [Pi.add_apply, p.onCore, q.onCore, map_add]

end Piece

namespace Family

variable {A : Region n} {G : Grids n} {r : ℝ} (p q : Family A G r)

def plus : Family A G r where
  wide := p.wide
  grows := p.grows
  term l := (p.term l).plus (q.term l)
  summable := by simpa only [Piece.plus, mul_add] using p.summable.add q.summable

theorem value_plus {T : CPoint n} (hT : T ∈ A.common) :
    (p.plus q).value T = p.value T + q.value T :=
  (p.summable_norm hT).of_norm.tsum_add (q.summable_norm hT).of_norm

theorem cost_plus : (p.plus q).cost = p.cost + q.cost := by
  simp only [cost, plus, Piece.plus, mul_add, p.summable.tsum_add q.summable]

theorem cost_scale (z : ℂ) : (p.scale z).cost = ‖z‖ * p.cost := by
  simp only [cost, scale, Piece.scale, mul_left_comm (r ^ _), tsum_mul_left]

theorem full_plus (d : Point n) (α : Exponent n) : (p.plus q).full d α = p.full d α + q.full d α := by
  simp only [full, fullPart, plus, Piece.plus, map_add]
  exact (p.summable_fullPart d α).of_norm.tsum_add (q.summable_fullPart d α).of_norm

theorem full_scale (z : ℂ) (d : Point n) (α : Exponent n) : (p.scale z).full d α = z * p.full d α := by
  simp only [full, fullPart, scale, Piece.scale, map_smul, smul_eq_mul, tsum_mul_left]

theorem eqOn_iff {d : Point n} (hd : A.admissible d) :
    Set.EqOn p.value q.value A.common ↔ p.full d = q.full d := by
  constructor
  · intro h
    exact p.full_unique q hd hd ((A.eventually_common hd).mono fun _ hx => h hx)
  · intro h T hT
    have he : ∀ α, (p.plus (q.scale (-1))).full d α = 0 := fun α => by
      rw [full_plus, full_scale, h, neg_one_mul, add_neg_cancel]
    have hz := ((p.plus (q.scale (-1))).recovery hd).mpr he hT
    rwa [value_plus _ _ hT, value_scale, neg_one_mul, ← sub_eq_add_neg, Pi.zero_apply,
      sub_eq_zero] at hz

end Family

namespace InChamber

variable {f g : Point n → ℂ} (hf : InChamber f) (hg : InChamber g)

include hf in
theorem scale (z : ℂ) : InChamber (z • f) := by
  obtain ⟨D, hD⟩ := hf
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨A, r, p, hm, hp⟩ := hD d hd
  refine ⟨A, r, p.scale z, hm, ?_⟩
  filter_upwards [hp] with x hx
  exact (p.value_scale z _).trans (congrArg (z * ·) hx)

include hf hg in
theorem add : InChamber (f + g) := by
  obtain ⟨D, hD⟩ := hf.common hg
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨A, r, p, q, hm, hp, hq⟩ := hD d hd
  refine ⟨A, r, p.plus q, hm, ?_⟩
  filter_upwards [hp, hq, A.eventually_common (hm.admissible hd p.wide)] with x hx hy hT
  exact (p.value_plus q hT).trans (congrArg₂ (· + ·) hx hy)

include hf in
theorem neg : InChamber (-f) := by
  simpa using hf.scale (-1)

include hf hg in
theorem sub : InChamber (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- (C2) for arbitrary chamber representatives, on a common positive box. -/
theorem injective : hf.expansion = hg.expansion ↔ f =ᶠ[orthant n] g := by
  refine ⟨fun he => ?_, hf.expansion_congr hg⟩
  obtain ⟨D, hD⟩ := hf.common hg
  obtain ⟨A, r, p, q, hm, hp, hq⟩ := hD D.center D.center_mem
  have hd := hm.admissible D.center_mem p.wide
  rw [hf.expansion_eq p hd hp, hg.expansion_eq q hd hq] at he
  have hu := (p.eqOn_iff q hd).mpr he
  filter_upwards [A.eventually_common hd, hp, hq] with x hx hy hz
  exact hy.symm.trans ((hu hx).trans hz)

theorem expansion_add : (hf.add hg).expansion = hf.expansion + hg.expansion := by
  obtain ⟨D, hD⟩ := hf.common hg
  obtain ⟨A, r, p, q, hm, hp, hq⟩ := hD D.center D.center_mem
  have hd := hm.admissible D.center_mem p.wide
  have he : Region.values D.center (p.plus q).value =ᶠ[orthant n] f + g := by
    filter_upwards [A.eventually_common hd, hp, hq] with x hx hy hz
    exact (p.value_plus q hx).trans (congrArg₂ (· + ·) hy hz)
  rw [(hf.add hg).expansion_eq (p.plus q) hd he, hf.expansion_eq p hd hp, hg.expansion_eq q hd hq]
  exact funext (p.full_plus q _)

theorem expansion_scale (z : ℂ) : (hf.scale z).expansion = z • hf.expansion := by
  obtain ⟨D, hD⟩ := hf
  have hf : InChamber f := ⟨D, hD⟩
  obtain ⟨A, r, p, hm, hp⟩ := hD D.center D.center_mem
  have hd := hm.admissible D.center_mem p.wide
  have he : Region.values D.center (p.scale z).value =ᶠ[orthant n] z • f :=
    hp.mono fun x hx => (p.value_scale z _).trans (congrArg (z * ·) hx)
  rw [(hf.scale z).expansion_eq (p.scale z) hd he, hf.expansion_eq p hd hp]
  exact funext (p.full_scale z _)

end InChamber
end Dulac.Algebra
