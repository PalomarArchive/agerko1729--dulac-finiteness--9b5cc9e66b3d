module

public import Dulac.Surface.Boundary
public import Dulac.Surface.Transport

@[expose] public section

/-! # Lifting a patch disjoint from the centre of a blow-up -/

namespace Dulac.Surface.Patch

open Set Filter Function
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Set E} {p x : E} (B : Patch D x) (S : Energy E) (k : ℕ) (hn : x ≠ p)

noncomputable section

theorem physical_off (hn : x ≠ p) :
    ∀ᶠ u in 𝓝 (0 : Plane), S.up p (B.lift u) ∈ S.lifted D p ↔ B.lift u ∈ D := by
  filter_upwards [B.lt.eventually (eventually_ne_nhds hn)] with u hu
  refine ⟨?_, fun h => ⟨_,⟨h,hu⟩,rfl⟩⟩
  rintro ⟨z,hz,he⟩
  have hh : z = B.lift u := congrArg Prod.fst he
  exact hh ▸ hz.1

def off : Patch (S.lifted D p) (S.up p x) where
  coord := B.coord ∘ Prod.fst
  lift := S.up p ∘ B.lift
  ac := B.ac.comp_of_eq analyticAt_fst rfl
  al := (S.up_an hn).comp_of_eq B.al B.l0
  c0 := B.c0
  l0 := congrArg _ B.l0
  cl := B.cl
  lc := by
    filter_upwards [(continuous_fst.tendsto (S.up p x)).eventually
      (B.lc.and (eventually_ne_nhds hn))] with y hy hm
    simp only [comp_apply, hy.1 (S.proj_mem hm), S.off hm hy.2]
  interior := by
    filter_upwards [eventually_eventually_nhds.mpr (B.physical_off S hn),B.interior] with u he hd hu
    exact (he.and (hd (he.self_of_nhds.mp hu))).mono fun _ h => h.1.mpr h.2
  P := B.P
  Q := B.Q
  rate := fun u => S.speed p k (B.lift u) * B.rate u
  ar := ((S.speed_an k hn).comp_of_eq B.al B.l0).mul B.ar
  nz := by rw [B.l0]; exact mul_ne_zero (S.speed_pos k hn).ne' B.nz

theorem boundary_off (hb : B.Boundary) : (B.off S k hn).Boundary := by
  constructor
  · intro f hf h0
    exact (hb.arc f hf h0).congr
      ((show Tendsto f (𝓝 0) (𝓝 0) from h0 ▸ hf.continuousAt.tendsto).eventually
        (B.physical_off S hn))
  · intro hz v
    have hx : x ∉ D := fun hh => hz ⟨_,⟨hh,hn⟩,rfl⟩
    obtain ⟨c,hc⟩ := hb.side hx v
    exact ⟨c, (hc.and ((line_lim v).eventually (B.physical_off S hn))).mono
      fun _ h hm => h.1 (h.2.mp hm)⟩

theorem transport_off [CompleteSpace E] {X : E → E} (hm : B.Models X) :
    (B.off S k hn).OnPhysical (S.transport p k X) := by
  filter_upwards [(continuous_fst.tendsto (S.up p x)).eventually
    (hm.and (B.lc.and (B.ct.eventually B.al.eventually_analyticAt)))] with y hy hz
  have hproj := S.proj_mem (subset_closure hz)
  obtain ⟨he,hl,ha⟩ := hy
  have hne : y.1 ≠ p := by obtain ⟨_,hh,rfl⟩ := hz; exact hh.2
  have he' := hl hproj
  have hd : DifferentiableAt ℝ (S.up p) (B.lift (B.coord y.1)) := by
    rw [he']; exact (S.up_an hne).differentiableAt
  change S.transport p k X y = fderiv ℝ (S.up p ∘ B.lift) (B.coord y.1)
    ((S.speed p k (B.lift (B.coord y.1)) * B.rate (B.coord y.1)) • field B.P B.Q (B.coord y.1))
  rw [fderiv_comp _ hd ha.differentiableAt, ContinuousLinearMap.comp_apply, he', mul_smul,
    map_smul, Energy.transport, he hproj]
  rfl

end
end Dulac.Surface.Patch
