module

public import Dulac.Dynamics.ReturnSlope
public import Dulac.Saddle.Reflection
public import Dulac.Saddle.Tails

@[expose] public section

/-!
# Regular continuation to the adapted saddle sections

Within a chart square, the two analytic coordinate maps are local
inverses. Along either axis, perturbing an incident gate extends it
to the corresponding adapted mark by an analytic map of nonzero
derivative.
-/

namespace Dulac.Saddle.Coordinates

open Set Function Filter Surface
open scoped Topology

variable {X : Plane → Plane} {o : Plane} {ρ : ℝ} {U : Set Plane}
  (C : Coordinates X o ρ U)

/-- The open chart square in original coordinates. -/
def zone := {z | ‖C.coord z‖ < 2 ∧ C.lift (C.coord z) = z}

theorem lift_mem_zone {z : Plane} (hz : ‖z‖ < 2) : C.lift z ∈ C.zone := by
  simp [zone,C.right _ hz.le,hz]

theorem zone_sub : C.zone ⊆ U := fun _ hz => hz.2 ▸ C.mem _ hz.1.le

theorem isOpen_zone : IsOpen C.zone := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  let u := C.coord z
  let L := fderiv ℝ C.lift u
  have hi : Injective L := by
    intro x y he
    have hh := congrArg (fderiv ℝ C.coord (C.lift u)) he
    exact (C.differential hz.1 x).symm.trans (hh.trans (C.differential hz.1 y))
  have hs : L.range = ⊤ := LinearMap.range_eq_top.mpr
    (LinearMap.surjective_of_injective (f := L.toLinearMap) hi)
  have he := (C.analytic _ hz.1.le).1.hasStrictFDerivAt.map_nhds_eq_of_surj hs
  rw [hz.2] at he
  rw [← he,mem_map]
  filter_upwards [continuous_norm.continuousAt (Iio_mem_nhds hz.1)] with v hv
  exact C.lift_mem_zone hv

theorem zone_mem : C.zone ∈ 𝓝 o := by
  apply C.isOpen_zone.mem_nhds
  simpa only [C.origin] using C.lift_mem_zone (z := 0) (by norm_num)

theorem zone_reflect (a b : ℝ) (ha : a^2 = 1) (hb : b^2 = 1) :
    (C.reflect a b ha hb).zone = C.zone := by
  ext p
  change ‖reflectMap a b (C.coord p)‖ < 2 ∧ C.lift (reflectMap a b (reflectMap a b (C.coord p))) = p ↔ _
  rw [reflect_norm ha hb,reflect_involutive ha hb]
  rfl

theorem analytic_coord {z : Plane} (hz : z ∈ C.zone) : AnalyticAt ℝ C.coord z := by
  simpa only [hz.2] using (C.analytic _ hz.1.le).2.1

theorem entry_marked : Nonempty (MarkedSection (-X) C.entry) := by
  have hz : ‖((0,1):Plane)‖ < 2 := by norm_num [Prod.norm_def]
  have hm : C.entry 0 ∈ C.zone := C.lift_mem_zone hz
  have ha := C.analytic_coord hm
  have he : C.coord (C.entry 0) = (0,1) := C.right _ hz.le
  refine ⟨⟨C.entry_transverse.1,fun z => (C.coord z).2,fun z => (C.coord z).1,
    analyticAt_snd.comp ha,?_,analyticAt_fst.comp ha,congrArg Prod.fst he,?_⟩⟩
  · rw [ha.differentiableAt.hasFDerivAt.snd.fderiv]
    simpa using C.entry_transverse.2.2.ne
  · filter_upwards [C.isOpen_zone.mem_nhds hm] with z hz' hh
    have heq : ((C.coord z).1,1) = C.coord z := by
      rw [he] at hh
      exact Prod.ext rfl hh.symm
    exact (congrArg C.lift heq).trans hz'.2

theorem exit_marked : Nonempty (MarkedSection X C.exit) := by
  have hz : ‖((1,0):Plane)‖ < 2 := by norm_num [Prod.norm_def]
  have hm : C.exit 0 ∈ C.zone := C.lift_mem_zone hz
  have ha := C.analytic_coord hm
  have he : C.coord (C.exit 0) = (1,0) := C.right _ hz.le
  refine ⟨⟨C.exit_transverse.1,fun z => (C.coord z).1,fun z => (C.coord z).2,
    analyticAt_fst.comp ha,?_,analyticAt_snd.comp ha,congrArg Prod.snd he,?_⟩⟩
  · rw [ha.differentiableAt.hasFDerivAt.fst.fderiv]
    exact C.exit_transverse.2.2.ne'
  · filter_upwards [C.isOpen_zone.mem_nhds hm] with z hz' hh
    have heq : (1,(C.coord z).2) = C.coord z := by
      rw [he] at hh
      exact Prod.ext hh.symm rfl
    exact (congrArg C.lift heq).trans hz'.2

theorem entry_transition {σ : ℝ → Plane} (hX : AnalyticOnNhd ℝ X U) (hσ : TransverseArc X σ)
    {u : ℝ} (hu : u ∈ Ioo 0 1) (he : σ 0 = C.lift (0,u)) :
    ∃ f : ℝ → ℝ, AnalyticAt ℝ f 0 ∧ f 0 = 0 ∧ deriv f 0 ≠ 0 ∧
      ∀ᶠ s in 𝓝 0, Runs X C.zone (C.entry (f s)) (σ s) := by
  obtain ⟨T,hT,y,hy,h₀,hT',hd⟩ := C.stable_arc hu.1 hu.2
  have hrun : Runs X C.zone (C.entry 0) (σ 0) := by
    refine ⟨T,fun t => C.lift (0,y t),hT,by simp [entry,h₀],by simp [hT',he],?_⟩
    intro t ht
    refine ⟨hd t ht,C.lift_mem_zone ?_⟩
    have hpos : 0 ≤ y t := hu.1.le.trans (hT' ▸ hy.antitone ht.2)
    have hle : y t ≤ 1 := (hy.antitone ht.1).trans_eq h₀
    simp [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg hpos]
    linarith
  have hs : TransverseArc (-X) σ :=
    ⟨hσ.1,by simpa [det,sub_eq_add_neg,add_comm] using neg_ne_zero.mpr hσ.2⟩
  obtain ⟨M⟩ := C.entry_marked
  obtain ⟨f,hf,hf₀,hdf,hf'⟩ := analytic_transition hs M C.isOpen_zone
    (hX.neg.mono C.zone_sub) hrun.reverse
  exact ⟨f,hf,hf₀,hdf,hf'.mono fun _ h => by simpa using h.reverse⟩

theorem exit_transition {σ : ℝ → Plane} (hX : AnalyticOnNhd ℝ X U) (hσ : TransverseArc X σ)
    {u : ℝ} (hu : u ∈ Ioo 0 1) (he : σ 0 = C.lift (u,0)) :
    ∃ f : ℝ → ℝ, AnalyticAt ℝ f 0 ∧ f 0 = 0 ∧ deriv f 0 ≠ 0 ∧
      ∀ᶠ s in 𝓝 0, Runs X C.zone (σ s) (C.exit (f s)) := by
  obtain ⟨T,hT,y,hy,h₀,hT',hd⟩ := C.unstable_arc hu.1 hu.2
  have hrun : Runs X C.zone (σ 0) (C.exit 0) := by
    refine ⟨T,fun t => C.lift (y t,0),hT,by simp [h₀,he],by simp [exit,hT'],?_⟩
    intro t ht
    refine ⟨hd t ht,C.lift_mem_zone ?_⟩
    have hpos : 0 ≤ y t := hu.1.le.trans (h₀ ▸ hy.monotone ht.1)
    have hle : y t ≤ 1 := (hy.monotone ht.2).trans_eq hT'
    simp [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg hpos]
    linarith
  obtain ⟨M⟩ := C.exit_marked
  exact analytic_transition hσ M C.isOpen_zone (hX.mono C.zone_sub) hrun

end Dulac.Saddle.Coordinates
