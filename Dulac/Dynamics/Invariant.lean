module

public import Dulac.Dynamics.Hausdorff
public import Dulac.Uniqueness
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

/-!
# Limits of complete integral curves

An ambient polynomial vector field need not be complete. For invariance
of a Hausdorff limit we take the pointwise limit of entire solutions in
a compact set along an ultrafilter. The bound on the vector field gives
equicontinuity, so convergence of the velocities is locally uniform.
-/

namespace Dulac

open Set Filter TopologicalSpace
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : E → E} {C : Set E}

/-- Every initial point has a complete solution in the set. For locally
Lipschitz fields, uniqueness makes this two-sided invariance. -/
def OrbitInvariant (X : E → E) (s : Set E) : Prop :=
  ∀ x ∈ s, ∃ γ : ℝ → E, γ 0 = x ∧ (∀ t, HasDerivAt γ (X (γ t)) t) ∧ ∀ t, γ t ∈ s

theorem IsPeriodicOrbit.orbitInvariant {s : Set E} (h : IsPeriodicOrbit X s) :
    OrbitInvariant X s := by
  obtain ⟨γ, hγ, _, _, rfl⟩ := h
  rintro _ ⟨a, rfl⟩
  exact ⟨fun t => γ (t + a), by simp, solution_shift hγ a, fun t => mem_range_self (t + a)⟩

theorem OrbitInvariant.mem {s : Set E} (h : OrbitInvariant X s) (hX : LocallyLipschitz X)
    {γ : ℝ → E} (hγ : ∀ t, HasDerivAt γ (X (γ t)) t) {a : ℝ} (ha : γ a ∈ s)
    (t : ℝ) : γ t ∈ s := by
  obtain ⟨η, h₀, hη, hmem⟩ := h _ ha
  have he := solution_eq hX (solution_shift hγ a) hη (a := 0) (by simpa using h₀.symm)
  rw [← he] at hmem
  simpa only [sub_add_cancel] using hmem (t - a)

section Curves

variable {ι : Type*} {l : Filter ι} {γ : ι → ℝ → E} {η : ℝ → E}

theorem uniform_speed_bound (hC : IsCompact C) (hX : ContinuousOn X C)
    (hγ : ∀ i t, HasDerivAt (γ i) (X (γ i t)) t) (hmem : ∀ i t, γ i t ∈ C) :
    ∃ B : ℝ≥0, ∀ i, LipschitzWith B (γ i) := by
  obtain ⟨B, hB⟩ := hC.bddAbove_image hX.nnnorm
  refine ⟨B, fun i => lipschitzWith_of_nnnorm_deriv_le
    (fun t => (hγ i t).differentiableAt) ?_⟩
  intro t
  rw [(hγ i t).deriv]
  exact hB ⟨γ i t, hmem i t, rfl⟩

omit [NormedSpace ℝ E] in
/-- At a time where a family with bounded speed converges, it converges
to the same limit even when the time varies. -/
theorem tendsto_time_of_lipschitz {t : ℝ} {x : E} {B : ℝ≥0}
    (hB : ∀ i, LipschitzWith B (γ i)) (ht : Tendsto (fun i => γ i t) l (𝓝 x)) :
    Tendsto (fun p : ι × ℝ => γ p.1 p.2) (l ×ˢ 𝓝 t) (𝓝 x) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h₁ : Tendsto (fun p : ι × ℝ => dist p.2 t) (l ×ˢ 𝓝 t) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp tendsto_snd
  have h₂ : Tendsto (fun p : ι × ℝ => dist (γ p.1 t) x) (l ×ˢ 𝓝 t) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp (ht.comp tendsto_fst)
  have hsum := (h₁.const_mul (B : ℝ)).add h₂
  rw [mul_zero, add_zero] at hsum
  refine squeeze_zero (fun _ => dist_nonneg) ?_ hsum
  intro p
  exact (dist_triangle _ (γ p.1 t) _).trans
    (add_le_add_left ((hB p.1).dist_le_mul _ _) _)

/-- Pointwise limits of solutions in a compact set are solutions. -/
theorem hasDerivAt_solution_limit [NeBot l] (hC : IsCompact C) (hX : ContinuousOn X C)
    (hγ : ∀ i t, HasDerivAt (γ i) (X (γ i t)) t) (hmem : ∀ i t, γ i t ∈ C)
    (ht : ∀ t, Tendsto (fun i => γ i t) l (𝓝 (η t))) (t : ℝ) :
    HasDerivAt η (X (η t)) t := by
  obtain ⟨B, hB⟩ := uniform_speed_bound hC hX hγ hmem
  have hη (s : ℝ) : η s ∈ C :=
    hC.isClosed.mem_of_tendsto (ht s) (.of_forall fun i => hmem i s)
  have hlip : LipschitzWith B η := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    exact le_of_tendsto ((ht a).dist (ht b))
      (.of_forall fun i => (hB i).dist_le_mul a b)
  have happ := tendsto_time_of_lipschitz hB (ht t)
  have hXη : Tendsto (fun p : ι × ℝ => X (η p.2)) (l ×ˢ 𝓝 t) (𝓝 (X (η t))) :=
    ((hX.comp_continuous hlip.continuous hη).tendsto t).comp tendsto_snd
  have hXγ : Tendsto (fun p : ι × ℝ => X (γ p.1 p.2)) (l ×ˢ 𝓝 t) (𝓝 (X (η t))) :=
    (hX _ (hη t)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨happ, .of_forall fun p => hmem p.1 p.2⟩)
  have hd : TendstoUniformlyOnFilter (fun i s => X (γ i s)) (fun s => X (η s)) l (𝓝 t) :=
    tendstoUniformlyOnFilter_iff_tendsto.mpr
      ((hXη.prodMk_nhds hXγ).mono_right (nhds_le_uniformity _))
  exact hasDerivAt_of_tendstoUniformlyOnFilter hd (.of_forall fun p => hγ p.1 p.2)
    (.of_forall ht)

private theorem exists_solution_ultralimit (u : Ultrafilter ι)
    (hC : IsCompact C) (hX : ContinuousOn X C)
    (hγ : ∀ i t, HasDerivAt (γ i) (X (γ i t)) t) (hmem : ∀ i t, γ i t ∈ C) :
    ∃ η : ℝ → E, (∀ t, HasDerivAt η (X (η t)) t) ∧
      ∀ t, Tendsto (fun i => γ i t) u (𝓝 (η t)) := by
  have he (t : ℝ) : ∃ x ∈ C, Tendsto (fun i => γ i t) u (𝓝 x) := by
    apply hC.ultrafilter_le_nhds' (u.map (fun i => γ i t))
    change ∀ᶠ i in (u : Filter ι), γ i t ∈ C
    exact Eventually.of_forall (fun i => hmem i t)
  choose η _ ht using he
  exact ⟨η, hasDerivAt_solution_limit hC hX hγ hmem ht, ht⟩

/-- Continuous dependence on an initial value for a family of complete
solutions confined to a common compact set. -/
theorem tendsto_solution (hC : IsCompact C) (hX : LocallyLipschitz X)
    (hγ : ∀ i t, HasDerivAt (γ i) (X (γ i t)) t) (hmem : ∀ i t, γ i t ∈ C)
    (hη : ∀ t, HasDerivAt η (X (η t)) t)
    {a : ℝ} (ha : Tendsto (fun i => γ i a) l (𝓝 (η a))) (t : ℝ) :
    Tendsto (fun i => γ i t) l (𝓝 (η t)) := by
  refine (tendsto_iff_ultrafilter _ _ _).mpr fun u hu => ?_
  obtain ⟨z, hz, ht⟩ := exists_solution_ultralimit u hC hX.continuous.continuousOn hγ hmem
  have he : z = η := solution_eq hX hz hη (tendsto_nhds_unique (ht a) (ha.mono_left hu))
  rw [he] at ht
  exact ht t

end Curves

/-- Invariance of a Hausdorff limit without assuming that the ambient field
has a complete flow. -/
theorem Hausdorff.orbitInvariant {ι : Type*} {l : Filter ι} [NeBot l]
    {K : ι → NonemptyCompacts E} {G : NonemptyCompacts E}
    (h : Tendsto K l (𝓝 G)) (hC : IsCompact C) (hX : ContinuousOn X C)
    (hK : ∀ i, (K i : Set E) ⊆ C) (hI : ∀ i, OrbitInvariant X (K i)) :
    OrbitInvariant X G := by
  intro x hx
  obtain ⟨z, hz, ht⟩ := (Hausdorff.mem_iff h).mp hx
  choose γ h₀ hγ hm using fun i => hI i (z i) (hz i)
  let u := Ultrafilter.of l
  have hu : (u : Filter ι) ≤ l := Ultrafilter.of_le l
  obtain ⟨η, hη, hh⟩ := exists_solution_ultralimit u hC hX hγ (fun i t => hK i (hm i t))
  refine ⟨η, ?_, hη, ?_⟩
  · apply tendsto_nhds_unique (hh 0)
    simpa only [h₀] using ht.mono_left hu
  · exact fun t => Hausdorff.mem_of_tendsto (h.mono_left hu) (fun i => hm i t) (hh t)

/-- At a minimum of a differentiable height on an invariant set its
derivative in the field direction vanishes. -/
theorem OrbitInvariant.velocity_tangent {s : Set E} (h : OrbitInvariant X s)
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E} (hx : x ∈ s)
    (hd : HasFDerivAt f f' x) (hm : ∀ y ∈ s, f x ≤ f y) : f' (X x) = 0 := by
  obtain ⟨γ, h₀, hγ, hs⟩ := h x hx
  subst x
  have hmn : IsLocalMin (f ∘ γ) 0 := Eventually.of_forall fun t => hm _ (hs t)
  exact hmn.hasDerivAt_eq_zero (hd.comp_hasDerivAt 0 (hγ 0))

/-- Distinct compact periodic orbits confined to a compact region have an
invariant connected Hausdorff limit. The family may consist of limit cycles. -/
theorem Hausdorff.extract_orbits {S : Set (Set E)} (hS : S.Infinite) (hC : IsCompact C)
    (hX : ContinuousOn X C) (hper : ∀ s ∈ S, IsPeriodicOrbit X s) (hs : ∀ s ∈ S, s ⊆ C) :
    ∃ (K : ℕ → NonemptyCompacts E) (G : NonemptyCompacts E),
      Function.Injective K ∧ (∀ i, (K i : Set E) ∈ S) ∧
      Tendsto K atTop (𝓝 G) ∧ (G : Set E) ⊆ C ∧ IsConnected (G : Set E) ∧
      OrbitInvariant X G := by
  obtain ⟨K, G, hi, hKS, ht, hG, hc⟩ :=
    extract hS hC (fun s h => (hper s h).isCompact) (fun s h => (hper s h).isConnected) hs
  exact ⟨K, G, hi, hKS, ht, hG, hc, orbitInvariant ht hC hX (fun i => hs _ (hKS i))
    fun i => (hper _ (hKS i)).orbitInvariant⟩

end Dulac
