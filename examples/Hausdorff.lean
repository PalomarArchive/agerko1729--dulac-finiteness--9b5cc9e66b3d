module

public import Dulac.Dynamics.Invariant

@[expose] public section

/-!
# Two equivalent definitions of isolation

Run with `lake env lean examples/Hausdorff.lean`. Any nonempty invariant
subset of a periodic orbit must contain the entire orbit. This excludes
convergence to a proper subset when a sequence of periodic orbits lies
in shrinking open neighborhoods of the given orbit.
-/

noncomputable section

namespace Dulac.Hausdorff

open Set Filter TopologicalSpace Metric
open scoped Topology

variable {X : Plane → Plane} {s : Set Plane}

private def compactOrbit (hs : IsPeriodicOrbit X s) : NonemptyCompacts Plane :=
  ⟨⟨s, hs.isCompact⟩, hs.isConnected.nonempty⟩

private theorem invariant_eq (hX : LocallyLipschitz X) (hs : IsPeriodicOrbit X s)
    {G : NonemptyCompacts Plane} (hG : OrbitInvariant X G) (hsub : (G : Set Plane) ⊆ s) :
    G = compactOrbit hs := by
  apply NonemptyCompacts.ext
  refine Subset.antisymm hsub ?_
  change s ⊆ (G : Set Plane)
  obtain ⟨γ, hγ, _, _, rfl⟩ := hs
  obtain ⟨x, hx⟩ := G.nonempty
  obtain ⟨a, rfl⟩ := hsub hx
  rintro _ ⟨t, rfl⟩
  exact hG.mem hX hγ hx t

private theorem isolated_iff (hX : LocallyLipschitz X) (hs : IsPeriodicOrbit X s) :
    IsLimitCycle X s ↔
      ∃ ε > (0 : ℝ), ∀ t : Set Plane, IsPeriodicOrbit X t → hausdorffDist t s < ε → t = s := by
  constructor
  · rintro ⟨_, U, ho, hu, he⟩
    have hh : ∀ᶠ K : NonemptyCompacts Plane in 𝓝 (compactOrbit hs), (K : Set Plane) ⊆ U :=
      (NonemptyCompacts.isOpen_subsets_of_isOpen ho).mem_nhds hu
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp hh
    refine ⟨ε, hε, fun t ht hd => he t ht ?_⟩
    exact hb (show dist (compactOrbit ht) (compactOrbit hs) < ε from hd)
  rintro ⟨ε, hε, he⟩
  refine ⟨hs, ?_⟩
  by_contra! hn
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_ball 0
  let U (n : ℕ) := ball (0 : Plane) R ∩ {x | infDist x s < 1 / ((n : ℝ) + 1)}
  have ho (n : ℕ) : IsOpen (U n) :=
    isOpen_ball.inter (isOpen_lt (continuous_infDist_pt s) continuous_const)
  have hu (n : ℕ) : s ⊆ U n := by
    intro x hx
    refine ⟨hR hx, ?_⟩
    change infDist x s < _
    rw [infDist_zero_of_mem hx]
    positivity
  choose T hp hsub hne using fun n => hn (U n) (ho n) (hu n)
  let K (n : ℕ) := compactOrbit (hp n)
  have hk (n : ℕ) : (K n : Set Plane) ⊆ closedBall 0 R :=
    fun _ hx => ball_subset_closedBall (hsub n hx).1
  have hc := isCompact_closedBall (0 : Plane) R
  obtain ⟨G, _, φ, hm, ht⟩ := exists_subseq hc hk
  have hi := orbitInvariant ht hc hX.continuous.continuousOn
    (fun n => hk (φ n)) (fun n => (hp (φ n)).orbitInvariant)
  have hg : (G : Set Plane) ⊆ s := by
    intro x hx
    obtain ⟨z, hz, hzx⟩ := (mem_iff ht).mp hx
    have hd : Tendsto (fun n => infDist (z n) s) atTop (𝓝 0) :=
      squeeze_zero (fun _ => infDist_nonneg) (fun n => (hsub (φ n) (hz n)).2.le)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm.tendsto_atTop)
    apply (hs.isCompact.isClosed.mem_iff_infDist_zero hs.isConnected.nonempty).mpr
    exact tendsto_nhds_unique ((continuous_infDist_pt s).continuousAt.tendsto.comp hzx) hd
  rw [invariant_eq hX hs hi hg] at ht
  obtain ⟨n, h⟩ := (ht.eventually (ball_mem_nhds _ hε)).exists
  exact hne (φ n) (he _ (hp (φ n)) h)

theorem limitCycle_iff (P Q : Poly) (s : Set Plane) :
    IsLimitCycle (field P Q) s ↔ IsPeriodicOrbit (field P Q) s ∧
      ∃ ε > (0 : ℝ), ∀ t : Set Plane, IsPeriodicOrbit (field P Q) t →
        Metric.hausdorffDist t s < ε → t = s := by
  have h := (contDiff_field P Q).locallyLipschitz
  exact ⟨fun hs => ⟨hs.1, (isolated_iff h hs.1).mp hs⟩,
    fun hs => (isolated_iff h hs.1).mpr hs.2⟩

end Dulac.Hausdorff

#print axioms Dulac.Hausdorff.limitCycle_iff
