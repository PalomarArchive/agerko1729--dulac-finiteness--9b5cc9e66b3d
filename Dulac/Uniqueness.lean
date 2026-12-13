module

public import Dulac.Trajectory
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-!
# Regularity and uniqueness of entire orbits

The uniqueness argument only uses a local Lipschitz constant. In particular
there is no global growth or completeness hypothesis on the polynomial field.
-/

namespace Dulac

open Set Filter
open scoped Topology

theorem analytic_eval (P : Poly) : AnalyticOnNhd ℝ (eval P) univ := by
  intro z _
  apply AnalyticAt.aeval_mvPolynomial (f := fun x : Plane => ![x.1, x.2]) _ P
  intro i
  fin_cases i
  · exact analyticAt_fst
  · exact analyticAt_snd

theorem analytic_field (P Q : Poly) : AnalyticOnNhd ℝ (field P Q) univ :=
  (analytic_eval P).prod (analytic_eval Q)

theorem contDiff_eval (P : Poly) : ContDiff ℝ 1 (eval P) :=
  (analytic_eval P).contDiff

theorem contDiff_field (P Q : Poly) : ContDiff ℝ 1 (field P Q) :=
  (analytic_field P Q).contDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : E → E} {γ η : ℝ → E} {s s' : Set E}

/-- Two entire solutions agreeing at one time agree everywhere. -/
theorem solution_eq (hX : LocallyLipschitz X)
    (hγ : ∀ t, HasDerivAt γ (X (γ t)) t) (hη : ∀ t, HasDerivAt η (X (η t)) t)
    {a : ℝ} (ha : γ a = η a) : γ = η := by
  have hcγ : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  have hcη : Continuous η := continuous_iff_continuousAt.mpr fun t => (hη t).continuousAt
  have hu : IsClopen {t | γ t = η t} := by
    refine ⟨isClosed_eq hcγ hcη, isOpen_iff_mem_nhds.mpr ?_⟩
    intro t ht
    change γ t = η t at ht
    obtain ⟨K, U, hU, hL⟩ := hX (γ t)
    have h₁ : ∀ᶠ u in 𝓝 t, γ u ∈ U := hcγ.continuousAt hU
    have h₂ : ∀ᶠ u in 𝓝 t, η u ∈ U := hcη.continuousAt (ht ▸ hU)
    exact ODE_solution_unique_of_eventually (v := fun _ => X) (s := fun _ => U)
      (Eventually.of_forall fun _ => hL) (h₁.mono fun u hu => ⟨hγ u, hu⟩)
      (h₂.mono fun u hu => ⟨hη u, hu⟩) ht
  have hall : {t | γ t = η t} = univ := hu.eq_univ ⟨a, ha⟩
  funext t
  exact show t ∈ {t | γ t = η t} from hall.symm ▸ mem_univ t

theorem IsPeriodicOrbit.isCompact (hs : IsPeriodicOrbit X s) : IsCompact s := by
  obtain ⟨γ, hγ, ⟨T, hT, hp⟩, _, rfl⟩ := hs
  exact hp.compact_of_continuous hT.ne'
    (continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt)

theorem IsPeriodicOrbit.isConnected (hs : IsPeriodicOrbit X s) : IsConnected s := by
  obtain ⟨γ, hγ, _, _, rfl⟩ := hs
  exact isConnected_range (continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt)

theorem IsPeriodicOrbit.ne_zero (hs : IsPeriodicOrbit X s) (hX : ContDiff ℝ 1 X)
    {x : E} (hx : x ∈ s) : X x ≠ 0 := by
  obtain ⟨γ, hγ, _, ⟨b, c, hbc⟩, rfl⟩ := hs
  obtain ⟨a, ha⟩ := hx
  intro hzero
  have hc : ∀ t : ℝ, HasDerivAt (fun _ => x) (X x) t := by
    rw [hzero]
    exact fun t => hasDerivAt_const t x
  have he := solution_eq hX.locallyLipschitz hγ hc ha
  exact hbc ((congrFun he b).trans (congrFun he c).symm)

theorem limitCycles_zero : limitCycles (fun _ : E => (0 : E)) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨x, hx⟩ := hs.1.isConnected.nonempty
  exact hs.1.ne_zero contDiff_const hx rfl

theorem solution_shift (hγ : ∀ t, HasDerivAt γ (X (γ t)) t) (a t : ℝ) :
    HasDerivAt (fun u => γ (u + a)) (X (γ (t + a))) t := by
  simpa only [one_smul, Function.comp_def, id_eq] using
    (hγ (t + a)).scomp t ((hasDerivAt_id t).add_const a)

/-- Nonconstant periodic trajectories of a locally Lipschitz field cannot cross. -/
theorem IsPeriodicOrbit.eq_of_meet (hs : IsPeriodicOrbit X s) (hs' : IsPeriodicOrbit X s')
    (hX : LocallyLipschitz X) (h : (s ∩ s').Nonempty) : s = s' := by
  obtain ⟨γ, hγ, _, _, rfl⟩ := hs
  obtain ⟨η, hη, _, _, rfl⟩ := hs'
  obtain ⟨x, ⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  have he : (fun u => γ (u + a)) = (fun u => η (u + b)) :=
    solution_eq hX (solution_shift hγ a) (solution_shift hη b)
      (a := 0) (by simpa using ha.trans hb.symm)
  have hr (f : ℝ → E) (c : ℝ) : range (fun u => f (u + c)) = range f := by
    apply Subset.antisymm
    · rintro _ ⟨u, rfl⟩
      exact ⟨u + c, rfl⟩
    · rintro _ ⟨u, rfl⟩
      exact ⟨u - c, congrArg f (sub_add_cancel u c)⟩
  rw [← hr γ a, ← hr η b, he]

end Dulac
