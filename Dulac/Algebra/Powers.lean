module

public import Dulac.Algebra.ChamberDivision
public import Dulac.Algebra.Collection

@[expose] public section

/-!
# Powers and translation of support

A lifted power has a single-term presentation in every admissible
direction. Its phase is removed before passing to the physical germ.
-/

noncomputable section

open Filter Topology
open scoped NNReal

namespace Dulac.Algebra

variable {n : ℕ}

theorem liftPower_coords (α : Exponent n) (d x : Point n) (h : ∀ i, 0 < x i) :
    liftPower α (Region.coords d x) = (monomial x α : ℂ) * phases d α := by
  simp [liftPower, power_coords d x _ _ (h _), Finset.prod_mul_distrib, monomial, phases]

theorem analytic_liftPower (α : Exponent n) (U : Set (CPoint n)) :
    CurveAnalytic (liftPower α) U := by
  intro γ t hγ _
  change AnalyticAt ℂ (fun z => ∏ i, Recovery.power (α i) (γ z i)) t
  refine Finset.analyticAt_fun_prod _ fun i _ => ?_
  exact analyticAt_power (analyticAt_pi_iff.mp hγ i) _

theorem exists_powerGrid (a : ℝ≥0) : ∃ G : Recovery.Grid, Generated G ∧ (a : ℝ) ∈ G.points := by
  let g := fun _ : Unit => (1 : ℝ)
  have h : ∀ i, 0 < g i := fun _ => zero_lt_one
  have hm : (1 : ℝ) ∈ (Recovery.Grid.generated g h).points := ⟨fun _ => 1, by simp [Recovery.Grid.count, g]⟩
  obtain ⟨K, hK, hk⟩ := (Recovery.Grid.FG.of_generated g h).scale a.property
  exact ⟨K, hK, by simpa using hk 1 hm⟩

abbrev physicalPower (α : Exponent n) (x : Point n) : ℂ := monomial x α

namespace Family

variable {G : Grids n} {A : Region n} {r : ℝ} (hw : Real.pi / 2 < A.θ) (hr : 1 < r)

def pureTerm (α : Index G) (z : ℂ) (c : ℝ)
    (h : ∀ T ∈ A.base, ‖z * liftPower α.val T‖ ≤ c) : Family A G r where
  wide := hw
  grows := hr
  term l :=
    { f := fun T => (if l = 0 then z else 0) * liftPower α.val T
      analytic := fun hγ hT => analyticAt_const.mul (analytic_liftPower α.val _ hγ hT)
      bound := if l = 0 then c else 0
      norm_le := by
        intro T hT
        split
        · exact h T hT.1
        · simp
      restriction := ProductSer.term (A.deep l) α (if l = 0 then z else 0)
      onCore := fun T => (ProductSer.point_term T α _).symm }
  summable := by
    exact (hasSum_single 0 (fun i hi => by simp [hi])).summable

theorem value_pureTerm (α : Index G) (z : ℂ) (c : ℝ) (h) (T : CPoint n) :
    (pureTerm hw hr α z c h).value T = z * liftPower α.val T := by
  simp [value, pureTerm, ite_mul]

theorem cost_pureTerm (α : Index G) (z : ℂ) (c : ℝ) (h) :
    (pureTerm hw hr α z c h).cost = c := by
  simp [cost, pureTerm, mul_ite]

theorem full_pureTerm (α : Index G) (z : ℂ) (c : ℝ) (h) (d : Point n) (β : Exponent n) :
    (pureTerm hw hr α z c h).full d β = if β = α.val then phases d β * z else 0 := by
  have heq (l : ℕ) : (pureTerm hw hr α z c h).fullPart d β l =
      if l = 0 then (if β = α.val then phases d β * z else 0) else 0 := by
    change ProductSer.full _ _ _ _ (ProductSer.term (A.deep l) α _) = _
    rw [ProductSer.full_term]
    by_cases hl : l = 0 <;> simp [hl]
  simp [full, heq]

def physical (α : Index G) (d : Point n) : Family A G r :=
  pureTerm hw hr α (phases d α.val)⁻¹ ‖(phases d α.val)⁻¹‖ fun T hT => by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (liftPower_norm_le A _ hT)

theorem values_physical (α : Index G) (d : Point n) :
    Region.values d (physical hw hr α d).value =ᶠ[orthant n] physicalPower α.val := by
  filter_upwards [eventually_pos n] with x hx
  rw [Region.values, physical, value_pureTerm, liftPower_coords _ _ _ hx, mul_left_comm,
    inv_mul_cancel₀ (phases_ne_zero _ _), mul_one]

theorem full_physical (α : Index G) (d : Point n) (β : Exponent n) :
    (physical hw hr α d).full d β = if β = α.val then 1 else 0 := by
  rw [physical, full_pureTerm]
  by_cases he : β = α.val <;> simp [he, phases_ne_zero]

end Family

theorem ChamberData.Represents₂.left {D : ChamberData n} {f g : Point n → ℂ}
    (h : D.Represents₂ f g) : D.Represents f := by
  intro d hd
  obtain ⟨A, r, p, _, hm, hv, _⟩ := h d hd
  exact ⟨A, r, p, hm, hv⟩

theorem ChamberData.Represents₂.right {D : ChamberData n} {f g : Point n → ℂ}
    (h : D.Represents₂ f g) : D.Represents g := by
  intro d hd
  obtain ⟨A, r, _, q, hm, _, hv⟩ := h d hd
  exact ⟨A, r, q, hm, hv⟩

namespace InChamber

variable {f : Point n → ℂ}

theorem expansion_outside (hf : InChamber f) {D : ChamberData n} (hD : D.Represents f)
    {α : Exponent n} (hα : ¬ InGrid D.grids α) : hf.expansion α = 0 := by
  obtain ⟨A, r, p, hm, hv⟩ := hD D.center D.center_mem
  rw [hf.expansion_eq p (hm.admissible D.center_mem p.wide) hv]
  exact p.full_outside _ hα

theorem power (α : Exponent n) : InChamber (physicalPower α) := by
  choose G hG hα using fun i => exists_powerGrid (α i)
  let D : ChamberData n := ⟨G, hG, ∅, fun _ => 1, fun _ => zero_lt_one, 1, zero_lt_one, by simp⟩
  let A : Region n := ⟨fun _ => ⟨2, 1, by norm_num, by norm_num⟩, ∅, Real.pi, Real.pi_pos⟩
  have hw : Real.pi / 2 < A.θ := half_lt_self Real.pi_pos
  have hr : (1 : ℝ) < 2 := by norm_num
  exact ⟨D, fun d _ => ⟨A, 2, Family.physical hw hr ⟨α, hα⟩ d,
    ⟨rfl, fun _ => rfl⟩, Family.values_physical hw hr ⟨α, hα⟩ d⟩⟩

theorem expansion_power (α β : Exponent n) :
    (power α).expansion β = if β = α then 1 else 0 := by
  choose G hG hα using fun i => exists_powerGrid (α i)
  let A : Region n := ⟨fun _ => ⟨2, 1, by norm_num, by norm_num⟩, ∅, Real.pi, Real.pi_pos⟩
  have hw : Real.pi / 2 < A.θ := half_lt_self Real.pi_pos
  have hr : (1 : ℝ) < 2 := by norm_num
  let a : Index G := ⟨α, hα⟩
  have hd : A.admissible 0 := by simp [Region.admissible, A]
  rw [(power α).expansion_eq (Family.physical hw hr a 0) hd (Family.values_physical hw hr a 0),
    Family.full_physical]

theorem const (z : ℂ) : InChamber (fun _ : Point n => z) := by
  refine ((power (0 : Exponent n)).scale z).congr (Eventually.of_forall fun x => ?_)
  simp [physicalPower, Dulac.Algebra.monomial]

theorem expansion_power_mul (α : Exponent n) (hf : InChamber f) (β : Exponent n) :
    ((power α).mul hf).expansion (α + β) = hf.expansion β := by
  obtain ⟨D, hD⟩ := (power α).common hf
  rw [expansion_mul (power α) hf hD, Finset.sum_eq_single (α, β)]
  · simp [expansion_power]
  · intro p hp hne
    have hn : p.1 ≠ α := by
      intro h
      have he := ((mem_pairs _).mp hp).2.2
      rw [h] at he
      exact hne (Prod.ext h (add_left_cancel he))
    rw [expansion_power, ite_eq_right hn, zero_mul]
  · intro h
    by_cases ha : InGrid D.grids α
    · have hb : ¬ InGrid D.grids β := fun hb => h ((mem_pairs _).mpr ⟨ha, hb, rfl⟩)
      simp [hf.expansion_outside hD.right hb]
    · simp [(power α).expansion_outside hD.left ha]

end InChamber
end Dulac.Algebra
