module

public import Dulac.Algebra.InParam

@[expose] public section

/-!
# Parameter evaluation in a chamber

A zero-constant argument is made small simultaneously with the
parameter family. Derivatives and constant limits are properties
of the actual functions on the orthant.
-/

noncomputable section

open Filter Topology
open scoped NNReal

namespace Dulac.Algebra

variable {n : ℕ} {A : Region n} {G : Grids n} {r : ℝ}
  {d : Point n} {F : Point n → ℂ → ℂ}

theorem Family.tendsto_values (p : Family A G r) (hd : A.admissible d) :
    Tendsto (Region.values d p.value) (orthant n) (𝓝 (p.full 0 0)) := by
  rw [← p.full_const d]
  exact (p.expands hd).tendsto

namespace Param

variable (p : Param A G r)

theorem tendsto_values (hd : A.admissible d) :
    Tendsto (fun x => p.values d x.1 x.2) (joint n) (𝓝 ((p.term 0).full 0 0)) := by
  let f := fun (x : Point n × ℂ) k => (p.term k).value (Region.coords d x.1) * x.2 ^ k
  let g := fun k => (p.term k).full 0 0 * (0 : ℂ) ^ k
  have he : ∀ k, Tendsto (fun x => f x k) (joint n) (𝓝 (g k)) := fun k =>
    (((p.term k).tendsto_values hd).comp tendsto_fst).mul (tendsto_snd.pow k)
  have hb : ∀ᶠ x in joint n, ∀ k, ‖f x k‖ ≤ (p.term k).cost * p.ρ ^ k := by
    filter_upwards [tendsto_fst.eventually (A.eventually_common hd), joint_radius p.pos] with x hx hz k
    unfold f
    rw [norm_mul, norm_pow]
    exact mul_le_mul ((p.term k).norm_value hx) (pow_le_pow_left₀ (norm_nonneg _) hz.le k)
      (pow_nonneg (norm_nonneg _) k) (p.term k).cost_nonneg
  have hg : ∑' k, g k = (p.term 0).full 0 0 := by
    rw [tsum_eq_single 0 (fun k hk => by simp [g, hk])]
    simp [g]
  rw [← hg]
  exact tendsto_tsum_of_dominated_convergence p.summable he hb

theorem traces (hd : A.admissible d) (hp : ∀ᶠ x in joint n, p.values d x.1 x.2 = F x.1 x.2) :
    ∀ᶠ x in orthant n, (p.term 0).value (Region.coords d x) = F x 0 ∧
      HasDerivAt (F x) ((p.term 1).value (Region.coords d x)) 0 := by
  filter_upwards [hp.curry, A.eventually_common hd] with x hx ht
  have he : p.value (Region.coords d x) =ᶠ[𝓝 0] F x := hx
  exact ⟨(p.value_zero _).symm.trans he.eq_of_nhds, (p.hasDerivAt ht).congr_of_eventuallyEq he.symm⟩

end Param

namespace InParam

variable (hF : InParam F)

include hF in
theorem differentiable : ∀ᶠ x in orthant n, DifferentiableAt ℂ (F x) 0 := by
  obtain ⟨D, hD⟩ := hF
  obtain ⟨A, r, p, hm, hp⟩ := hD D.center D.center_mem
  exact (p.traces (hm.admissible D.center_mem p.wide) hp).mono fun _ hx => hx.2.differentiableAt

include hF in
theorem zero : InChamber (fun x => F x 0) := by
  obtain ⟨D, hD⟩ := hF
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨A, r, p, hm, hp⟩ := hD d hd
  exact ⟨A, r, p.term 0, hm, (p.traces (hm.admissible hd p.wide) hp).mono fun _ hx => hx.1⟩

include hF in
theorem derivative : InChamber (fun x => deriv (F x) 0) := by
  obtain ⟨D, hD⟩ := hF
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨A, r, p, hm, hp⟩ := hD d hd
  exact ⟨A, r, p.term 1, hm, (p.traces (hm.admissible hd p.wide) hp).mono fun _ hx => hx.2.deriv.symm⟩

theorem tendsto : Tendsto (fun x => F x.1 x.2) (joint n) (𝓝 (hF.zero.expansion 0)) := by
  obtain ⟨D, hD⟩ := hF
  obtain ⟨A, r, p, hm, hp⟩ := hD D.center D.center_mem
  have ha := hm.admissible D.center_mem p.wide
  have he : Region.values D.center (p.term 0).value =ᶠ[orthant n] fun x => F x 0 :=
    (p.traces ha hp).mono fun _ hx => hx.1
  have hF : InParam F := ⟨D, hD⟩
  rw [hF.zero.expansion_eq _ ha he, Family.full_const]
  exact (p.tendsto_values ha).congr' hp

include hF in
theorem eval {u : Point n → ℂ} (hu : InChamber u) (ht : Tendsto u (orthant n) (𝓝 0)) :
    InChamber (fun x => F x (u x)) := by
  obtain ⟨D, hD⟩ := hF.common (lift hu)
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨A, r, p, q, hm, hp, hq⟩ := hD d hd
  have ha := hm.admissible hd p.wide
  let v := q.term 0
  have hv : Region.values d v.value =ᶠ[orthant n] u := (q.traces (F := fun x _ => u x) ha hq).mono fun _ hx => hx.1
  have hz : v.full 0 0 = 0 := tendsto_nhds_unique ((v.tendsto_values ha).congr' hv) ht
  obtain ⟨k, hk⟩ := ((v.cost_traceFamily_tendsto D.generated).eventually (gt_mem_nhds p.pos)).exists
  let w := v.traceFamily D.generated k
  let P := p.restrict (A.shrink_refines k) p.wide (fun _ => Set.Subset.rfl) p.grows le_rfl
  obtain ⟨s, _, he⟩ := P.eval D.generated w hk.le
  refine ⟨A.shrink k, r, s, hm.shrink k, ?_⟩
  filter_upwards [(A.shrink k).eventually_common ha, (tendsto_id.prodMk ht).eventually hp, hv]
    with x hT hp hv
  have hew : w.value (Region.coords d x) = u x := by
    rw [v.value_traceFamily _ _ ((A.shrink_refines k).common_subset hT), hz, sub_zero]
    exact hv
  change s.value _ = _
  rw [he _ hT, hew]
  exact hp

end InParam
end Dulac.Algebra
