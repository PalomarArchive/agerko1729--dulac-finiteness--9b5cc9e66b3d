module

public import Dulac.Saddle.AdaptedPassage

@[expose] public section

/-! # Uniqueness and transversality of the saddle passage -/

noncomputable section

open Set Filter Topology

namespace Dulac.Saddle.Coordinates
open Axis

variable {X : Point → Point} {o : Point} {ρ : ℝ} {U : Set Point}
  (C : Coordinates X o ρ U)

lemma differential {z : Point} (hz : ‖z‖ < 2) (v : Point) :
    fderiv ℝ C.coord (C.lift z) (fderiv ℝ C.lift z v) = v := by
  have hi : C.coord ∘ C.lift =ᶠ[𝓝 z] id :=
    (continuousAt_id.norm.eventually_lt continuousAt_const hz).mono (fun w hw ↦ C.right w hw.le)
  have hd := hi.fderiv_eq (𝕜 := ℝ)
  obtain ⟨ha,hb,_⟩ := C.analytic z hz.le
  rw [fderiv_comp _ hb.differentiableAt ha.differentiableAt,fderiv_id] at hd
  exact congrArg (fun l : Point →L[ℝ] Point ↦ l v) hd

theorem push {z : Point} (hz : ‖z‖ < 2) :
    fderiv ℝ C.coord (C.lift z) (X (C.lift z)) = C.speed z • C.data.model ρ z := by
  rw [←C.model z hz.le,C.differential hz]

theorem entry_transverse :
    AnalyticAt ℝ C.entry 0 ∧
    fderiv ℝ C.coord (C.entry 0) (deriv C.entry 0) = (1,0) ∧
    (fderiv ℝ C.coord (C.entry 0) (X (C.entry 0))).2 < 0 := by
  have hz : ‖((0,1):Point)‖ < 2 := by norm_num [Prod.norm_def]
  have ha := (C.analytic _ hz.le).1
  refine ⟨ha.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl,?_,?_⟩
  · have hd : HasDerivAt C.entry (fderiv ℝ C.lift (0,1) (1,0)) 0 :=
      ha.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ ↦ (x,(1:ℝ))) 0
        ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 1))
    rw [hd.deriv]
    exact C.differential hz _
  · unfold entry
    rw [C.push hz]
    have hp := C.pos _ hz.le
    have hρ := C.ratio_pos
    simp [Prepared.model,Prepared.perturb,mul_pos hp hρ]

theorem exit_transverse :
    AnalyticAt ℝ C.exit 0 ∧
    fderiv ℝ C.coord (C.exit 0) (deriv C.exit 0) = (0,1) ∧
    0 < (fderiv ℝ C.coord (C.exit 0) (X (C.exit 0))).1 := by
  have hz : ‖((1,0):Point)‖ < 2 := by norm_num [Prod.norm_def]
  have ha := (C.analytic _ hz.le).1
  refine ⟨ha.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl,?_,?_⟩
  · have hd : HasDerivAt C.exit (fderiv ℝ C.lift (1,0) (0,1)) 0 :=
      ha.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ ↦ ((1:ℝ),x)) 0
        ((hasDerivAt_const 0 1).prodMk (hasDerivAt_id 0))
    rw [hd.deriv]
    exact C.differential hz _
  · unfold exit
    rw [C.push hz]
    simpa [Prepared.model] using C.pos _ hz.le

lemma segment_unique {k : NNReal} (hl : LipschitzOnWith k X U) {S T : ℝ}
    {f g : ℝ → Point} (h₀ : f 0 = g 0)
    (hf : ∀ t ∈ Icc 0 T, f t ∈ U ∧ HasDerivWithinAt f (X (f t)) (Icc 0 T) t)
    (hg : ∀ t ∈ Icc 0 S, g t ∈ U ∧ HasDerivWithinAt g (X (g t)) (Icc 0 S) t) :
    EqOn f g (Icc 0 (min S T)) := by
  have hi (A : ℝ) (v : ℝ → Point) (hv : ∀ t ∈ Icc 0 A,
        v t ∈ U ∧ HasDerivWithinAt v (X (v t)) (Icc 0 A) t) (hA : min S T ≤ A) :
      ContinuousOn v (Icc 0 (min S T)) ∧
      ∀ t ∈ Ico 0 (min S T), HasDerivWithinAt v (X (v t)) (Ici t) t ∧ v t ∈ U := by
    have hsub : Icc 0 (min S T) ⊆ Icc 0 A := Icc_subset_Icc_right hA
    refine ⟨fun t ht ↦ ((hv t (hsub ht)).2.mono hsub).continuousWithinAt,?_⟩
    intro t ht
    obtain ⟨hm,hd⟩ := hv t ⟨ht.1,ht.2.le.trans hA⟩
    exact ⟨hd.mono_of_mem_nhdsWithin (mem_of_superset (Icc_mem_nhdsGE (ht.2.trans_le hA))
      (Icc_subset_Icc_left ht.1)),hm⟩
  obtain ⟨cf,df⟩ := hi T f hf (min_le_right _ _)
  obtain ⟨cg,dg⟩ := hi S g hg (min_le_left _ _)
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ X) (s := fun _ ↦ U)
    (fun _ _ ↦ hl) cf (fun t ht ↦ (df t ht).1) (fun t ht ↦ (df t ht).2)
    cg (fun t ht ↦ (dg t ht).1) (fun t ht ↦ (dg t ht).2) h₀

/-- The first-exit condition makes the passage single-valued. -/
theorem unique {k : NNReal} (hl : LipschitzOnWith k X U) {s y y' : ℝ}
    (hp : C.Passes s y) (hq : C.Passes s y') : y = y' := by
  obtain ⟨T,hT,f,hf₀,_,hf,hf',_,he,_⟩ := hp
  obtain ⟨S,hS,g,hg₀,_,hg,hg',_,he',_⟩ := hq
  have hh := segment_unique hl (hf₀.trans hg₀.symm)
    (fun t ht ↦ ⟨(hf t ht).1,(hf t ht).2.1⟩) (fun t ht ↦ ⟨(hg t ht).1,(hg t ht).2.1⟩)
  rcases lt_trichotomy T S with h | h | h
  · have hi := hg' T ⟨hT.le,h⟩
    rw [←hh ⟨hT.le,le_min h.le le_rfl⟩,he] at hi
    exact (lt_irrefl _ hi).elim
  · subst S
    rw [hh ⟨hT.le,le_min le_rfl le_rfl⟩,he'] at he
    exact congrArg Prod.snd he.symm
  · have hi := hf' S ⟨hS.le,h⟩
    rw [hh ⟨hS.le,le_min le_rfl h.le⟩,he'] at hi
    exact (lt_irrefl _ hi).elim

end Dulac.Saddle.Coordinates
