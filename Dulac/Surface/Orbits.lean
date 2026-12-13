module

public import Dulac.Surface.Transport
public import Dulac.Geometry.Compactification

@[expose] public section

/-! # Lift and projection of isolated cycles under oriented blow-up -/

namespace Dulac.Surface.Energy

open Set Function Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D K : Set E} {p : E} (S : Energy E) {k : ℕ} {X : E → E} {Y : E × E → E × E}

theorem injective_up (p : E) : Injective (S.up p) := fun _ _ he => congrArg Prod.fst he

theorem project_injOn : InjOn Prod.fst (S.lifted D p) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
  exact congrArg (S.up p) he

theorem up_project {A : Set (E × E)} (h : A ⊆ S.lifted D p) : S.up p '' (Prod.fst '' A) = A := by
  rw [← image_comp]
  exact (image_congr (g := id) fun y hy => by
    obtain ⟨x,hx,rfl⟩ := h hy
    rfl).trans (image_id _)

theorem project_maps : MapsTo Prod.fst (S.lifted D p) (D \ {p}) := by rintro _ ⟨x,hx,rfl⟩; exact hx

theorem project_diff {x : E} (hx : x ≠ p) (w : E) : (fderiv ℝ (S.up p) x w).1 = w := by
  have hd := (S.up_an hx).differentiableAt.hasFDerivAt.fst
  exact congrArg (fun L : E →L[ℝ] E => L w) (hd.unique (hasFDerivAt_id x))

variable (hY : EqOn Y (S.transport p k X) (S.lifted D p))
include hY

theorem orbit_up (h : IsPeriodicOrbit X K) (hm : K ⊆ D \ {p}) :
    IsPeriodicOrbit Y (S.up p '' K) := by
  have hs : IsPeriodicOrbit (fun x => S.speed p k x • X x) K :=
    h.smul (fun _ hx => (S.speed_an k (hm hx).2).continuousAt.continuousWithinAt)
      (fun _ hx => (S.speed_pos k (hm hx).2).ne') (fun _ _ => rfl)
  refine hs.image_of_deriv (S.injective_up p).injOn fun γ t hx hd => ?_
  rw [hY (mem_image_of_mem _ (hm hx))]
  exact (S.up_an (hm hx).2).differentiableAt.hasFDerivAt.comp_hasDerivAt t hd

theorem orbit_down {A : Set (E × E)} (h : IsPeriodicOrbit Y A) (hm : A ⊆ S.lifted D p) :
    IsPeriodicOrbit X (Prod.fst '' A) := by
  have hz : Prod.fst '' A ⊆ D \ {p} := image_subset_iff.mpr fun _ hx => S.project_maps (hm hx)
  have hs : IsPeriodicOrbit (fun x => S.speed p k x • X x) (Prod.fst '' A) := by
    refine h.image_of_deriv (S.project_injOn.mono hm) fun γ t hx hd => ?_
    have hd' : HasDerivAt (Prod.fst ∘ γ) (Y (γ t)).1 t := by
      simpa [comp_def] using hd.hasFDerivAt.fst.hasDerivAt
    rw [hY (hm hx), transport, S.project_diff (S.project_maps (hm hx)).2] at hd'
    exact hd'
  exact hs.of_smul (fun _ hx => (S.speed_an k (hz hx).2).continuousAt.continuousWithinAt)
    (fun _ hx => (S.speed_pos k (hz hx).2).ne') (fun _ _ => rfl)

theorem cycle_up (hX : ContDiff ℝ 1 X) (hp : X p = 0) (h : K ∈ limitCyclesIn X D) :
    S.up p '' K ∈ limitCyclesIn Y (S.lifted D p) := by
  obtain ⟨hK,hs,U,ho,hU,hi⟩ := h
  have hm : K ⊆ D \ {p} := by
    intro x hx
    exact ⟨hs hx,fun he => hK.ne_zero hX hx ((congrArg X he).trans hp)⟩
  refine ⟨S.orbit_up hY hK hm,image_mono hm,Prod.fst ⁻¹' U,ho.preimage continuous_fst,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hU hx
  · intro A hA hd hu
    have he := hi _ (S.orbit_down hY hA hd)
      (image_subset_iff.mpr fun _ hx => (S.project_maps (hd hx)).1) (image_subset_iff.mpr hu)
    rw [← S.up_project hd, he]

theorem infinite_cycles (hX : ContDiff ℝ 1 X) (hp : X p = 0) (h : (limitCyclesIn X D).Infinite) :
    (limitCyclesIn Y (S.lifted D p)).Infinite :=
  (h.image (S.injective_up p).image_injective.injOn).mono
    (image_subset_iff.mpr fun _ hx => S.cycle_up hY hX hp hx)

end Dulac.Surface.Energy
