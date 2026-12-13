module

public import Dulac.Dynamics.GreatCircle
public import Dulac.Dynamics.SphericalCrossing

@[expose] public section

/-!
# Exclusion of regular periodic accumulation

In a spherical accumulation obtained from the upper hemisphere
the limit must meet an equilibrium. Under the additional local
cone-chart hypothesis the limit is a finite orbit graph.
-/

namespace Dulac.Geometry

open Set

variable {P Q : Poly} {w : Form P Q}

theorem Accumulation.not_periodic (a : Accumulation w) :
    ¬IsPeriodicOrbit w.velocity a.limit := by
  intro hp
  obtain ⟨x, hx⟩ := a.connected.nonempty
  have hn := hp.ne_zero w.analytic_velocity.contDiff hx
  obtain ⟨U, ho, hm, hc, ht⟩ := w.exists_transverse_ball hn
  have hm' : x ∈ greatSection (w.velocity x) U := ⟨hm, (dot_comm _ _).trans (w.tangent x)⟩
  obtain ⟨A⟩ := analyticSection_great (a.inClosure hx).1 (w.tangent x) hn (ht x hm)
    (ho.mem_nhds hm)
  exact Hausdorff.not_periodic_at_section a.converges a.injective w.analytic_velocity
    isCompact_sphere w.preservesPeriodic (fun i => (a.lifted_cycle i).1) hx A
    (greatSection_transverse ho hm' (ht x hm))
    (fun i => w.one_crossing_upper (a.lifted_cycle i).1.1 (a.lifted_cycle i).2 hc ht) hp

theorem Accumulation.has_singularity (a : Accumulation w) :
    ∃ x ∈ a.limit, w.velocity x = 0 := by
  by_contra! h
  have hf : {x ∈ (a.limit : Set Space) | w.velocity x = 0}.Finite :=
    finite_empty.subset fun x hx => (h x hx.1 hx.2).elim
  have hX : ContDiff ℝ 1 w.velocity := w.analytic_velocity.contDiff
  have he := a.singlePlaque.connections_cover hX.locallyLipschitz a.invariant a.limit.isCompact
    a.connected hf a.not_periodic
  obtain ⟨x, hx⟩ := a.connected.nonempty
  have hm : x ∈ {x ∈ (a.limit : Set Space) | w.velocity x ≠ 0} := ⟨hx, h x hx⟩
  rw [he] at hm
  obtain ⟨_, ⟨_, _, _, _, _, ⟨y, hy, hz, _⟩, _⟩, _⟩ := hm
  exact h y hy hz

theorem Accumulation.graph_of_coneCharts (a : Accumulation w) (hr : IsRelPrime P Q)
    (hchart : ∀ x ∈ a.limit, w.velocity x = 0 → HasConeChart w.velocity sphere x) :
    IsOrbitGraph w.velocity a.limit :=
  (a.periodic_or_graph hr hchart).resolve_left a.not_periodic

/-- The obstruction still to be excluded is accumulation at a singular
limit on the compactified sphere. -/
theorem dulacFiniteness_of_no_singular_accumulation
    (h : ∀ (P Q : Poly), IsRelPrime P Q → ∀ w : Form P Q, ∀ a : Accumulation w,
      (∃ x ∈ a.limit, w.velocity x = 0) → False) : DulacFiniteness :=
  dulacFiniteness_of_no_accumulation fun P Q hr w a => h P Q hr w a a.has_singularity

end Dulac.Geometry
