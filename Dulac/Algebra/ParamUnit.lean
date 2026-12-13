module

public import Dulac.Algebra.ShiftEval

@[expose] public section

/-!
# Unit evaluation with a retained ordinary parameter

Distribute the logarithm of the unit over the monomial variables.
Only the substitution parameter has to be real where the requested
value is taken. The independent ordinary parameter can be complex.
-/

noncomputable section

open Filter Topology
open scoped NNReal

namespace Dulac.Algebra

variable {n : ℕ}

def scaledShift (a : Point n) (z : ℂ) : CPoint n := fun i => -((a i : ℂ) * Complex.log (1 + z))

def scaledInput (a x : Point n) (z : ℂ) : Point n := fun i => x i * Real.exp (a i * Real.log (1 + z.re))

theorem analytic_scaledShift (a : Point n) : AnalyticAt ℂ (scaledShift a) 0 :=
  analyticAt_pi_iff.mpr fun _ => (analyticAt_const.mul ((analyticAt_const.add analyticAt_id).clog (by simp))).neg

theorem tendsto_scaledInput (a : Point n) : Tendsto (fun x => scaledInput a x.1 x.2) (joint n) (orthant n) := by
  refine tendsto_orthant_iff.mpr ⟨?_, tendsto_pi_nhds.mpr fun i => ?_⟩
  · filter_upwards [tendsto_fst.eventually (eventually_pos n)] with x hx i
    exact mul_pos (hx i) (Real.exp_pos _)
  have h : ContinuousAt (fun z : ℂ => Real.exp (a i * Real.log (1 + z.re))) 0 := by fun_prop (disch := simp)
  have ht := h.tendsto.comp (show Tendsto Prod.snd (joint n) (𝓝 (0 : ℂ)) from tendsto_snd)
  simpa [scaledInput] using ((tendsto_coord i).comp tendsto_fst).mul ht

theorem coords_scaledInput (a d x : Point n) (z : ℂ) (hx : ∀ i, 0 < x i) (hz : 0 < 1 + z.re)
    (hi : z.im = 0) : Region.coords d x + scaledShift a z = Region.coords d (scaledInput a x z) := by
  have he : 1 + z = ((1 + z.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hi]
  funext i
  simp only [Pi.add_apply, scaledShift, he, ← Complex.ofReal_log hz.le, ← Complex.ofReal_mul]
  apply Complex.ext
  · change -Real.log (x i) + -(a i * Real.log (1 + z.re)) = -Real.log (x i * Real.exp _)
    rw [Real.log_mul (hx i).ne' (Real.exp_ne_zero _), Real.log_exp, neg_add]
  · simp [Region.coords]

theorem monomial_scaledInput {a x : Point n} {b : Exponent n} {z : ℂ}
    (ha : mass b a = 1) (hx : ∀ i, 0 < x i) (hz : 0 < 1 + z.re) :
    monomial (scaledInput a x z) b = monomial x b * (1 + z.re) := by
  have ht : ∀ i, 0 < scaledInput a x z i := fun i => mul_pos (hx _) (Real.exp_pos _)
  rw [monomial_exp ht, monomial_exp hx]
  have he : mass b (fun i => Real.log (scaledInput a x z i)) =
      mass b (fun i => Real.log (x i)) + mass b a * Real.log (1 + z.re) := by
    simp only [mass, scaledInput, Real.log_mul (hx _).ne' (Real.exp_ne_zero _), Real.log_exp, mul_add,
      Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
  rw [he, ha, one_mul, Real.exp_add, Real.exp_log hz]

theorem InParam.shift_eval {F : Point n → ℂ → ℂ} (hf : InParam F) (a : Point n)
    {v : Point n → ℂ} (hv : InChamber v) (ht : Tendsto v (orthant n) (𝓝 0)) :
    ∃ H : Point n → ℂ → ℂ, InParam H ∧
      ∀ᶠ x in joint n, x.2.im = 0 → H x.1 x.2 = F (scaledInput a x.1 x.2) (v x.1) := by
  obtain ⟨D, hD⟩ := hf.common (InParam.lift hv)
  have h : ∀ d ∈ box n D.ε, ∃ (B : Region n) (r : ℝ) (q : Param B D.grids r), D.Matches B ∧
      ∀ᶠ x in joint n, x.2.im = 0 → q.values d x.1 x.2 = F (scaledInput a x.1 x.2) (v x.1) := by
    intro d hd
    obtain ⟨A, r, p, w, hm, hp, hw⟩ := hD d hd
    have ha := hm.admissible hd p.wide
    let u := w.term 0
    have hu : Region.values d u.value =ᶠ[orthant n] v :=
      (w.traces (F := fun x _ => v x) ha hw).mono fun _ hx => hx.1
    have hz : u.full 0 0 = 0 := tendsto_nhds_unique ((u.tendsto_values ha).congr' hu) ht
    obtain ⟨k, hk⟩ := ((u.cost_traceFamily_tendsto D.generated).eventually (gt_mem_nhds p.pos)).exists
    let P := p.restrict (A.shrink_refines k) p.wide (fun _ => Set.Subset.rfl) p.grows le_rfl
    let A' := A.shrink k
    let B := A'.translated 0
    have he : scaledShift a 0 = ofR (0 : Point n) := by funext i; simp [scaledShift]
    obtain ⟨s, hs, h⟩ := Region.translation_parameter P.wide (analytic_scaledShift a) he
    let U := (u.traceFamily D.generated k).restrict (Region.translated_refines P.wide 0)
      h.wide (fun _ => Set.Subset.rfl) p.grows le_rfl
    have hU : U.cost ≤ P.ρ := hk.le
    let q := h.evalParameter hs P D.generated U hU
    have hB := (hm.shrink k).translated 0
    have hmap : Tendsto (fun x => (scaledInput a x.1 x.2, v x.1)) (joint n) (joint n) :=
      (tendsto_scaledInput a).prodMk (ht.comp tendsto_fst)
    refine ⟨B, r, q, hB, ?_⟩
    filter_upwards [tendsto_fst.eventually (B.eventually_common (hB.admissible hd q.wide)),
      tendsto_fst.eventually (A.eventually_common ha), tendsto_fst.eventually (eventually_pos n),
      tendsto_fst.eventually hu, joint_unit_pos, joint_radius hs, hmap.eventually hp]
      with x hT hO hx hv' hpos hsmall hp' hi
    have hU' : U.value (Region.coords d x.1) = v x.1 := by
      change (u.traceFamily D.generated k).value (Region.coords d x.1) = _
      rw [u.value_traceFamily _ _ hO, hz, sub_zero]
      exact hv'
    change q.value _ _ = _
    rw [h.value_evalParameter hs P D.generated U hU hT hsmall, coords_scaledInput a d x.1 x.2 hx hpos hi, hU']
    exact hp'
  obtain ⟨A, r, p, hm, hp⟩ := h D.center D.center_mem
  refine ⟨p.values D.center, ⟨D, fun d hd => ?_⟩, hp⟩
  obtain ⟨B, s, q, hB, hq⟩ := h d hd
  refine ⟨B, s, q, hB, q.eq_of_real p (hB.admissible hd q.wide) (hm.admissible D.center_mem p.wide) ?_⟩
  filter_upwards [hp, hq] with x hx hy hi
  exact (hy hi).trans (hx hi).symm

theorem InParam.eval_unit {f : Point 1 → ℂ → ℂ} (hf : InParam f) (b : Exponent n)
    (hb : b ≠ 0) {c : ℝ} (hc : 0 < c) {u v : Point n → ℂ}
    (hu : InChamber u) (ht : Tendsto u (orthant n) (𝓝 1))
    (hv : InChamber v) (hs : Tendsto v (orthant n) (𝓝 0)) :
    ∃ F : Point n → ℂ, InChamber F ∧
      ∀ᶠ x in orthant n, (u x).im = 0 → F x = f (fun _ => c * Dulac.Algebra.monomial x b * (u x).re) (v x) := by
  obtain ⟨j, hj⟩ : ∃ j, 0 < b j := by
    by_contra! hn
    exact hb (funext fun j => le_antisymm (hn j) zero_le)
  let M : Rows 1 n := fun _ => b
  have hm : ∀ i, ∃ j, 0 < M i j := fun _ => ⟨j, hj⟩
  let k : Point 1 := fun _ => c
  have hk : ∀ i, 0 < k i := fun _ => hc
  let a : Point n := Pi.single j (b j : ℝ)⁻¹
  have ha : mass b a = 1 := by
    rw [mass, Finset.sum_eq_single j]
    · simp [a, (NNReal.coe_pos.mpr hj).ne']
    · intro i _ hi; simp [a, Pi.single_eq_of_ne hi]
    · simp
  obtain ⟨H, hH, he⟩ := (hf.monomial M hm hk).shift_eval a hv hs
  have hw : InChamber (fun x => u x - 1) := hu.sub (InChamber.const 1)
  have hlim : Tendsto (fun x => u x - 1) (orthant n) (𝓝 0) := by simpa using ht.sub_const 1
  refine ⟨_, hH.eval hw hlim, ?_⟩
  filter_upwards [(tendsto_id.prodMk hlim).eventually (he.and joint_unit_pos), eventually_pos n] with x h hx hi
  obtain ⟨he, hz⟩ := h
  change (u x - 1).im = 0 → H x (u x - 1) = f (fun _ => c * Dulac.Algebra.monomial (scaledInput a x (u x - 1)) b) (v x) at he
  have hu' := monomial_scaledInput ha hx (z := u x - 1) hz
  rw [he (by simp [hi]), hu']
  simp [mul_assoc]

end Dulac.Algebra
