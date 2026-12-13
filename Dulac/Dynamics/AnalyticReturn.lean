module

public import Dulac.Dynamics.Passage
public import Dulac.Dynamics.Transverse
public import Dulac.Geometry.Compactification
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section

/-!
# Analytic returns and isolation (§8)

Near a transverse section of a periodic trajectory, the return
condition for a nearby single-crossing orbit is an analytic equation in
one real variable. A non-isolated zero makes the equation identically
true locally. In this case the corresponding closed trajectories
cannot be isolated, since nearby returning arcs remain uniformly close
for the whole return interval.
-/

namespace Dulac

open Set Function Filter TopologicalSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : E → E} {C S s : Set E} {x : E} {σ : ℝ → E}
  {ψ : ℝ × ℝ → E} {τ : ℝ → ℝ} {r : ℝ}

/-- A periodic trajectory meeting the phase space lies entirely in it. -/
def PreservesPeriodic (X : E → E) (C : Set E) : Prop :=
  ∀ s, IsPeriodicOrbit X s → (s ∩ C).Nonempty → s ⊆ C

/-- Local section data in an ambient Banach space. The height cuts out
the section in the phase space, and the local inverse to its
analytic parametrization is continuous at the basepoint. -/
structure AnalyticSection (X : E → E) (C S : Set E) (x : E) where
  height : E → ℝ
  arc : ℝ → E
  coord : E → ℝ
  base : arc 0 = x
  height_an : AnalyticAt ℝ height x
  tr : fderiv ℝ height x (X x) ≠ 0
  arc_an : AnalyticAt ℝ arc 0
  coord_cont : ContinuousAt coord x
  maps : ∀ᶠ a in 𝓝 0, arc a ∈ C ∩ S ∧ coord (arc a) = a
  level : ∀ᶠ y in 𝓝 x, y ∈ C → height y = height x → y ∈ S
  covers : ∀ᶠ y in 𝓝 x, y ∈ C ∩ S → arc (coord y) = y

/-- Fixed points of a trajectory family are isolated at any single
crossing of a relatively isolated periodic orbit. -/
theorem Travels.isolated_fixed (hX : LocallyLipschitz X) (hC : PreservesPeriodic X C)
    (hs : s ∈ limitCyclesIn X C) (hu : (s ∩ S).Subsingleton) (hx : σ r ∈ s)
    {k : E → ℝ} (h : ∀ᶠ a in 𝓝 r, Travels X σ ψ τ a ∧
      σ a ∈ C ∩ S ∧ k (σ a) = a ∧ X (σ a) ≠ 0) :
    ∀ᶠ a in 𝓝 r, ψ (a,τ a) = σ a → a = r := by
  obtain ⟨hp, _, U, ho, hsub, huniq⟩ := hs
  obtain ⟨hr, hm, hk, _⟩ := h.self_of_nhds
  have he := hr.eventually_subset ho (fun t ht => hsub (hr.mem hX hp.orbitInvariant hx t ht))
  filter_upwards [h, he] with a ha hsub' hfix
  obtain ⟨ht, ha', hk', hn⟩ := ha
  let K := (fun t => ψ (a,t)) '' Ico 0 (τ a)
  have hK : IsPeriodicOrbit X K := ht.closed hfix hn
  have hmem : σ a ∈ K := ⟨0, left_mem_Ico.mpr ht.pos, ht.start⟩
  have heq : K = s := huniq K hK (hC K hK ⟨σ a, hmem, ha'.1⟩)
    (image_subset_iff.mpr fun t ht' => hsub' t (Ico_subset_Icc_self ht'))
  exact hk'.symm.trans ((congrArg k (hu ⟨heq ▸ hmem, ha'.2⟩ ⟨hx, hm.2⟩)).trans hk)

namespace AnalyticSection

variable (A : AnalyticSection X C S x)
include A

theorem coord_base : A.coord x = 0 := by simpa only [A.base] using A.maps.self_of_nhds.2

theorem regular : X x ≠ 0 := fun he => A.tr (by rw [he, map_zero])

variable [CompleteSpace E]

/-- One passage along the base orbit brings any nearby intersection
of a single-crossing periodic orbit back to itself. The passage time
need not be minimal. -/
theorem returns (hX : AnalyticOnNhd ℝ X univ) (hp : IsPeriodicOrbit X s) (hx : x ∈ s) :
    ∃ (ψ : ℝ × ℝ → E) (τ : ℝ → ℝ),
      ∀ᶠ a in 𝓝 0, Travels X A.arc ψ τ a ∧
        ∀ K, IsPeriodicOrbit X K → K ⊆ C → (K ∩ S).Subsingleton → A.arc a ∈ K →
          ψ (a,τ a) = A.arc a := by
  obtain ⟨γ, hd, ⟨T, hT, hper⟩, _, hr⟩ := hp
  obtain ⟨b, hb⟩ := hr.symm ▸ hx
  let η (t : ℝ) := γ (t + b)
  have h₀ : η 0 = x := by simp [η, hb]
  have h₁ : η T = x := by simp [η, add_comm T, hper b, hb]
  have hL : LocallyLipschitz X := (show ContDiff ℝ 1 X from hX.contDiff).locallyLipschitz
  obtain ⟨ψ, τ, ht, he, hall⟩ := analytic_passage (γ := η) hT
    (fun t _ => solution_shift hd b t) (fun t _ => hX (η t) (mem_univ _)) A.arc_an
    (A.base.trans h₀.symm) (g := A.height)
    (by rw [h₁]; exact A.height_an) (by rw [h₁]; exact A.tr)
  have hbase : ψ (0,τ 0) = x := by rw [ht, he T (right_mem_Icc.mpr hT.le), h₁]
  have hend : Tendsto (fun a => ψ (a,τ a)) (𝓝 0) (𝓝 x) :=
    hbase ▸ hall.self_of_nhds.1.endpoint.continuousAt.tendsto
  refine ⟨ψ, τ, ?_⟩
  filter_upwards [hall, A.maps, hend.eventually A.level] with a ha hm hl
  refine ⟨ha.1, fun K hK hsub hu hmem => ?_⟩
  have hmem' := ha.1.mem hL hK.orbitInvariant hmem _ (right_mem_Icc.mpr ha.1.pos.le)
  exact hu ⟨hmem', hl (hsub hmem') (ha.2.trans (congrArg _ h₁))⟩ ⟨hmem, hm.1.2⟩

/-- Only the basepoint can lie on an isolated orbit crossing the
section exactly once, in a sufficiently small neighbourhood of the
periodic basepoint. -/
theorem no_nearby (hX : AnalyticOnNhd ℝ X univ) (hC : PreservesPeriodic X C)
    (hp : IsPeriodicOrbit X s) (hx : x ∈ s) :
    ∀ᶠ y in 𝓝 x, y ∈ S → ∀ K ∈ limitCyclesIn X C, (K ∩ S).Subsingleton → y ∈ K → y = x := by
  obtain ⟨ψ, τ, hall⟩ := A.returns hX hp hx
  have hL : LocallyLipschitz X := (show ContDiff ℝ 1 X from hX.contDiff).locallyLipschitz
  have hreg : ∀ᶠ a in 𝓝 0, X (A.arc a) ≠ 0 :=
    (hL.continuous.continuousAt.comp A.arc_an.continuousAt).eventually_ne (by simpa only [Function.comp_apply, A.base] using A.regular)
  have hdata : ∀ᶠ a in 𝓝 0, Travels X A.arc ψ τ a ∧
      A.arc a ∈ C ∩ S ∧ A.coord (A.arc a) = a ∧ X (A.arc a) ≠ 0 := by
    filter_upwards [hall, A.maps, hreg] with a ha hm hn
    exact ⟨ha.1, hm.1, hm.2, hn⟩
  have hsec : ∀ᶠ a in 𝓝 0, ∀ K ∈ limitCyclesIn X C, (K ∩ S).Subsingleton →
      A.arc a ∈ K → a = 0 := by
    rcases hall.self_of_nhds.1.endpoint.eventually_eq_or_eventually_ne A.arc_an with h | h
    · filter_upwards [h.eventually_nhds, hdata.eventually_nhds] with a ha hd K hK hu hm
      have hi := Travels.isolated_fixed hL hC hK hu hm hd
      have he := ha.and hi
      obtain ⟨b, ⟨hb, hb'⟩, hne⟩ :=
        ((he.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {a}ᶜ))).exists
      exact (hne (hb' hb)).elim
    · filter_upwards [eventually_nhdsWithin_iff.mp h, hall] with a ha hd K hK hu hm
      by_contra hn
      exact ha hn (hd.2 K hK.1 hK.2.1 hu hm)
  have hc : Tendsto A.coord (𝓝 x) (𝓝 0) := A.coord_base ▸ A.coord_cont.tendsto
  filter_upwards [A.covers, hc.eventually hsec] with y hy hloc hS K hK hu hm
  have he := hy ⟨hK.2.1 hm, hS⟩
  have hz := hloc K hK hu (he.symm ▸ hm)
  rw [← he, hz, A.base]

end AnalyticSection

theorem Hausdorff.not_periodic_at_section [CompleteSpace E]
    {K : ℕ → NonemptyCompacts E} {G : NonemptyCompacts E}
    (ht : Tendsto K atTop (𝓝 G)) (hi : Injective K)
    (hX : AnalyticOnNhd ℝ X univ) (hC : IsCompact C) (hpres : PreservesPeriodic X C)
    (hK : ∀ i, (K i : Set E) ∈ limitCyclesIn X C) (hx : x ∈ G)
    (A : AnalyticSection X C S x) (htr : ContainsTransversalAt X C S x)
    (hu : ∀ i, ((K i : Set E) ∩ S).Subsingleton) : ¬IsPeriodicOrbit X G := by
  intro hp
  have hL : LocallyLipschitz X := (show ContDiff ℝ 1 X from hX.contDiff).locallyLipschitz
  have he := eventually_meets ht hC hL (fun i => (hK i).2.1)
    (fun i => (hK i).1.orbitInvariant) hx htr (A.no_nearby hX hpres hp hx)
  have heq : ∀ᶠ i in atTop, K i = G := by
    filter_upwards [he] with i hm
    obtain ⟨y, hy, hloc, hS⟩ := hm
    have h := hloc hS _ (hK i) (hu i) hy
    exact NonemptyCompacts.ext ((hK i).1.eq_of_meet hp hL ⟨y, hy, h.symm ▸ hx⟩)
  obtain ⟨i, h⟩ := eventually_atTop.mp heq
  exact (Nat.lt_succ_self i).ne (hi ((h i le_rfl).trans (h _ (Nat.le_succ i)).symm))

end Dulac
