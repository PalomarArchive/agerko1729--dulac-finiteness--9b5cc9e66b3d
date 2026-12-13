module

public import Dulac.Dynamics.PlanarCrossing
public import Dulac.Dynamics.ProjectiveSection
public import Dulac.Dynamics.CycleLimit
public import Dulac.Geometry.Accumulation

@[expose] public section

/-!
# Single crossings at regular points, including at infinity

Every cycle in the spherical sequence meets each small transverse plane
through the origin at most once. This follows by joining two projected
intersections by a transverse affine segment and using Jordan separation.
-/

namespace Dulac.Geometry

open Set

variable {P Q : Poly}

theorem Form.one_crossing_upper (w : Form P Q) {s : Set Space}
    (hs : IsPeriodicOrbit w.velocity s) (hu : s ⊆ upper)
    {n : Space} {U : Set Space} (hc : Convex ℝ U)
    (htr : ∀ y ∈ U, dot n (w.velocity y) ≠ 0) :
    (s ∩ greatSection n U).Subsingleton := by
  rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩
  by_contra hn
  let d := proj b - proj a
  let σ (t : ℝ) := proj a + t • d
  have hd (t : ℝ) : HasDerivAt σ d t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add (proj a)
  have h := (w.orbit_proj hs hu).one_crossing (contDiff_field P Q)
    (I := Icc 0 1) ordConnected_Icc (fun t _ => hd t) continuousOn_const
    (fun _ ht => w.projected_transverse hc htr (hu ha) (hu hb) ha' hb' hn ht)
  have h₀ : σ 0 ∈ proj '' s := by simpa [σ] using mem_image_of_mem proj ha
  have h₁ : σ 1 ∈ proj '' s := by simpa [σ, d] using mem_image_of_mem proj hb
  exact zero_ne_one (h ⟨⟨le_rfl, zero_le_one⟩, h₀⟩ ⟨⟨zero_le_one, le_rfl⟩, h₁⟩)

variable {w : Form P Q}

theorem Accumulation.section (a : Accumulation w) {x : Space} (hx : w.velocity x ≠ 0) :
    ∃ S : Set Space, x ∈ S ∧
      (∀ y ∈ (a.limit : Set Space) ∩ S, ContainsTransversalAt w.velocity sphere S y) ∧
      ∀ i, ((a.lifted i : Set Space) ∩ S).Subsingleton := by
  obtain ⟨U, ho, hm, hc, ht⟩ := w.exists_transverse_ball hx
  refine ⟨greatSection (w.velocity x) U, ⟨hm, (dot_comm _ _).trans (w.tangent x)⟩,
    fun y hy => greatSection_transverse ho hy.2 (ht y hy.2.1), fun i => ?_⟩
  exact w.one_crossing_upper (a.lifted_cycle i).1.1 (a.lifted_cycle i).2 hc ht

theorem Accumulation.singlePlaque (a : Accumulation w) :
    SinglePlaque w.velocity a.limit := by
  have hX : ContDiff ℝ 1 w.velocity := w.analytic_velocity.contDiff
  apply a.invariant.singlePlaque isCompact_sphere (fun _ hx => (a.inClosure hx).1)
    hX.locallyLipschitz
  intro x hx hn
  obtain ⟨S, hxS, ht, hs⟩ := a.section hn
  exact ⟨S, hxS, ht x ⟨hx, hxS⟩, Hausdorff.single_crossing a.converges isCompact_sphere
    hX.locallyLipschitz (fun i => (a.lifted_cycle i).1.2.1)
    (fun i => (a.lifted_cycle i).1.1.orbitInvariant) ht hs⟩

theorem Accumulation.periodic_or_graph (a : Accumulation w) (hr : IsRelPrime P Q)
    (hchart : ∀ x ∈ a.limit, w.velocity x = 0 → HasConeChart w.velocity sphere x) :
    IsPeriodicOrbit w.velocity a.limit ∨ IsOrbitGraph w.velocity a.limit := by
  have hX : ContDiff ℝ 1 w.velocity := w.analytic_velocity.contDiff
  exact Hausdorff.periodic_or_graph a.converges isCompact_sphere hX.locallyLipschitz
    (fun i => (a.lifted_cycle i).1.1) (fun i => (a.lifted_cycle i).1.2.1)
    ((w.finite_zeros hr).subset (fun _ hx => ⟨(a.inClosure hx.1).1, hx.2⟩))
    hchart (fun _ _ hn => a.section hn)

end Dulac.Geometry
