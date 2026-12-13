module

public import Dulac.Dynamics.Circle
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

/-!
# A simple periodic trajectory has no periodic tangent angle

For the index argument of Section 8.1 it suffices to detect nonzero
turning. Average the velocity over a variable fraction of the period.
This continuously deforms the velocity into the half-period secant
without meeting zero. A periodic angle for the velocity would lift
this deformation to periodic angles. The half-period secants at
opposite parameters are negatives of each other, whereas a continuous
periodic real function takes the same value at some pair of opposite
parameters.
-/

namespace Dulac

open Set Function

noncomputable section

/-- Unit direction of a nonzero planar vector. -/
def unitDirection (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / ‖z‖, mem_sphere_zero_iff_norm.mpr (by simp [hz])⟩

theorem continuous_unitDirection {α : Type*} [TopologicalSpace α] {v : α → ℂ}
    (hc : Continuous v) (hn : ∀ t, v t ≠ 0) :
    Continuous (fun t => unitDirection (v t) (hn t)) := by
  exact (hc.div (Complex.continuous_ofReal.comp hc.norm)
    (fun t => by simpa using hn t)).subtype_mk _

/-- Periodicity in the first coordinate of a continuous family of
direction maps passes to a lift if it holds at height zero. -/
private theorem lift_periodic_angles {F : Plane → Circle} (hF : Continuous F)
    {T : ℝ} (hp : ∀ t r, F (t + T, r) = F (t, r))
    {θ : ℝ → ℝ} (hc : Continuous θ) (ht : Periodic θ T)
    (he : ∀ t, Circle.exp (θ t) = F (t, 0)) (r : ℝ) :
    ∃ η : ℝ → ℝ, Continuous η ∧ Periodic η T ∧ ∀ t, Circle.exp (η t) = F (t, r) := by
  have cov := Circle.isCoveringMap_exp
  obtain ⟨G, ⟨h₀, hG⟩, _⟩ :=
    cov.existsUnique_continuousMap_lifts ⟨F, hF⟩ (0, 0) (θ 0) (he 0)
  have hFG (p : Plane) : Circle.exp (G p) = F p := congrFun hG p
  have hGr (u : ℝ) : Continuous (fun t => G (t, u)) :=
    G.continuous.comp (continuous_id.prodMk continuous_const)
  have hb : (fun t => G (t, 0)) = θ :=
    cov.eq_of_comp_eq (hGr 0) hc (funext fun t => (hFG _).trans (he t).symm) 0 h₀
  let H : Plane → ℝ := fun p => G (p.1 + T, p.2)
  have hH : Continuous H :=
    G.continuous.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)
  have heq : H = G := by
    refine cov.eq_of_comp_eq hH G.continuous ?_ (0, 0) ?_
    · funext p
      exact (hFG _).trans ((hp _ _).trans (hFG _).symm)
    · exact (congrFun hb (0 + T)).trans ((ht 0).trans (congrFun hb 0).symm)
  exact ⟨fun t => G (t, r), hGr r, fun t => congrFun heq (t, r), fun t => hFG (t, r)⟩

/-- The averaged velocity extends the divided secant to step size zero. -/
private def averageVelocity (v : ℝ → ℂ) (t u : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..1, v (t + u * x)

private theorem continuous_averageVelocity {v : ℝ → ℂ} (hc : Continuous v) :
    Continuous (fun p : Plane => averageVelocity v p.1 p.2) := by
  unfold averageVelocity
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact hc.comp (continuous_fst.fst.add (continuous_fst.snd.mul continuous_snd))

private theorem averageVelocity_zero (v : ℝ → ℂ) (t : ℝ) :
    averageVelocity v t 0 = v t := by simp [averageVelocity]

private theorem averageVelocity_eq {v γ : ℝ → ℂ} (hc : Continuous v)
    (hd : ∀ t, HasDerivAt γ (v t) t) (t : ℝ) {u : ℝ} (hu : u ≠ 0) :
    averageVelocity v t u = u⁻¹ • (γ (t + u) - γ t) := by
  unfold averageVelocity
  rw [intervalIntegral.integral_comp_add_mul v hu t, mul_zero, add_zero, mul_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)]

/-- A regular simple periodic curve does not have a continuous
periodic real lift of its tangent directions. -/
theorem no_periodic_angle {γ v : ℝ → ℂ} {T : ℝ}
    (hT : 0 < T) (hper : Periodic γ T)
    (hd : ∀ t, HasDerivAt γ (v t) t) (hc : Continuous v) (hv : ∀ t, v t ≠ 0)
    (hinj : ∀ a, InjOn γ (Ico a (a + T))) {θ : ℝ → ℝ} (hθ : Continuous θ)
    (hp : Periodic θ T) (he : ∀ t, Circle.exp (θ t) = unitDirection (v t) (hv t)) :
    False := by
  have hh : 0 < T / 2 := half_pos hT
  let step := fun u : ℝ => min (T / 2) (max 0 u)
  have hstep (u : ℝ) : 0 ≤ step u ∧ step u ≤ T / 2 :=
    ⟨le_min hh.le (le_max_left _ _), min_le_left _ _⟩
  have h₀ : step 0 = 0 := by simp [step, hh.le]
  have h₁ : step (T / 2) = T / 2 := by simp [step, hh.le]
  let A := fun p : Plane => averageVelocity v p.1 (step p.2)
  have hA : Continuous A := by
    have hst : Continuous step := continuous_const.min (continuous_const.max continuous_id)
    exact (continuous_averageVelocity hc).comp (continuous_fst.prodMk (hst.comp continuous_snd))
  have hne (p : Plane) : A p ≠ 0 := by
    rcases p with ⟨t, u⟩
    change averageVelocity v t (step u) ≠ 0
    rcases (hstep u).1.eq_or_lt with hz | hpos
    · rw [← hz, averageVelocity_zero]
      exact hv t
    rw [averageVelocity_eq hc hd t hpos.ne']
    apply smul_ne_zero (inv_ne_zero hpos.ne')
    apply sub_ne_zero.mpr
    have hlt : step u < T := (hstep u).2.trans_lt (half_lt_self hT)
    intro heq
    have h := hinj t ⟨le_add_of_nonneg_right hpos.le, add_lt_add_right hlt t⟩
      ⟨le_rfl, lt_add_of_pos_right t hT⟩ heq
    exact (lt_add_of_pos_right t hpos).ne' h
  let F := fun p => unitDirection (A p) (hne p)
  have hbase (t u : ℝ) (hu : step u = 0) : Circle.exp (θ t) = F (t, u) := by
    simpa only [F, A, hu, averageVelocity_zero] using he t
  have hperiod (t u : ℝ) : F (t + T, u) = F (t, u) := by
    by_cases hz : step u = 0
    · rw [← hbase _ _ hz, ← hbase _ _ hz, hp]
    have heq : A (t + T, u) = A (t, u) := by
      simp only [A, averageVelocity_eq hc hd _ hz, add_right_comm t T, hper (t + step u), hper t]
    simp only [F, heq]
  have hodd (t : ℝ) : F (t + T / 2, T / 2) = -F (t, T / 2) := by
    have heq : A (t + T / 2, T / 2) = -A (t, T / 2) := by
      simp only [A, h₁, averageVelocity_eq hc hd _ hh.ne', add_assoc, add_halves, hper t,
        ← smul_neg, neg_sub]
    apply Circle.ext
    rw [Circle.coe_neg]
    simp only [F, unitDirection, heq, norm_neg, neg_div]
  obtain ⟨η, hη, hpη, heη⟩ := lift_periodic_angles (continuous_unitDirection hA hne)
    hperiod hθ hp (fun t => hbase t 0 h₀) (T / 2)
  obtain ⟨t, ht⟩ := equal_half_shift hη hpη
  apply Circle.neg_ne_self (F (t, T / 2))
  exact (hodd t).symm.trans ((heη _).symm.trans ((congrArg Circle.exp ht).trans (heη _)))

/-- The restriction of a planar vector field to a periodic trajectory
cannot extend to a continuous zero-free field on the plane. -/
theorem IsPeriodicOrbit.no_nonvanishing_extension {X : Plane → Plane} {s : Set Plane}
    (hs : IsPeriodicOrbit X s) (hX : ContDiff ℝ 1 X)
    {Y : Plane → Plane} (hc : Continuous Y) (hn : ∀ y, Y y ≠ 0) (he : EqOn Y X s) :
    False := by
  obtain ⟨γ, hγ, hp, hnc, hr⟩ := hs
  have hcg : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  obtain ⟨T, hT, hg⟩ := periods_eq_zmultiples hcg hnc hp
  have hper : Periodic γ T := show T ∈ periods γ from hg.symm ▸ AddSubgroup.mem_zmultiples T
  let e := Complex.equivRealProdCLM.symm
  let v := e ∘ Y
  have hv : Continuous v := e.continuous.comp hc
  have hvn (x : Plane) : v x ≠ 0 := e.map_ne_zero_iff.mpr (hn x)
  let F := fun p => unitDirection (v p) (hvn p)
  have hF : Continuous F := continuous_unitDirection hv hvn
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective (F 0)
  obtain ⟨θ, ⟨_, hθ⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨F, hF⟩ 0 θ₀ hθ₀
  have hd (t : ℝ) : HasDerivAt (e ∘ γ) (v (γ t)) t := by
    have hY := he (show γ t ∈ s from hr ▸ mem_range_self t)
    change HasDerivAt (e ∘ γ) (e (Y (γ t))) t
    rw [hY]
    exact e.hasFDerivAt.comp_hasDerivAt t (hγ t)
  have hi (a : ℝ) : InjOn (e ∘ γ) (Ico a (a + T)) := fun _ hx _ hy heq =>
    solution_injOn_period hX.locallyLipschitz hγ hT hg a hx hy (e.injective heq)
  exact no_periodic_angle hT (hper.comp e) hd (hv.comp hcg) (fun t => hvn (γ t)) hi
    (θ.continuous.comp hcg) (hper.comp θ) (fun t => congrFun hθ (γ t))

end

end Dulac
