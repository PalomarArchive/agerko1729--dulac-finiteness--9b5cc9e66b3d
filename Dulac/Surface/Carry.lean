module

public import Dulac.Surface.Crossing
public import Dulac.Surface.Orbits

@[expose] public section

/-! # Lifting the one-crossing property -/

namespace Dulac.Surface

open Filter Set Function
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Project only the open part of a transverse section. Transversality
descends by the chain rule since the section can locally be lifted back. -/
theorem Crossing.carry {X : E → E} {Y : F → F} {D : Set E} {A : Set F}
    (h : Crossing X D) (d : F → E) (l : E → F) (s : F → ℝ)
    (hd : MapsTo d A D) (ha : ∀ y ∈ A, AnalyticAt ℝ d y)
    (hl : ∀ y ∈ A, DifferentiableAt ℝ l (d y) ∧ l (d y) = y)
    (hv : ∀ y ∈ A, s y ≠ 0 ∧ Y y = fderiv ℝ l (d y) (s y • X (d y)))
    (ho : ∀ K, IsPeriodicOrbit Y K → K ⊆ A → IsPeriodicOrbit X (d '' K)) :
    Crossing Y A := by
  intro K hK hm f I hi hi' hf
  have hd' : d '' K ⊆ D := image_subset_iff.mpr fun _ hx => hd (hm hx)
  have hc : (I ∩ (d ∘ f) ⁻¹' (d '' K)).Subsingleton := by
    apply h (d '' K) (ho K hK hm) hd' _ I hi hi'
    intro t ht
    obtain ⟨ht',hy,hu⟩ := hf t ht
    have han := (ha _ hy).comp ht'
    refine ⟨han,hd hy,?_⟩
    have he : f =ᶠ[𝓝 t] l ∘ d ∘ f :=
      eventually_of_mem (hi.mem_nhds ht) fun u hu => (hl _ (hf _ hu).2.1).2.symm
    have hder := (hl _ hy).1.hasFDerivAt.comp_hasDerivAt (f := d ∘ f) t han.differentiableAt.hasDerivAt
    rw [(hv _ hy).2, (hder.congr_of_eventuallyEq he).deriv] at hu
    exact Independent.of_map _ hu (hv _ hy).1
  exact fun _ ht _ hu => hc ⟨ht.1,mem_image_of_mem _ ht.2⟩ ⟨hu.1,mem_image_of_mem _ hu.2⟩

theorem Energy.crossing (S : Energy E) {p : E} {k : ℕ} {X : E → E} {Y : E × E → E × E}
    {D : Set E} (h : Crossing X D) (hy : EqOn Y (S.transport p k X) (S.lifted D p)) :
    Crossing Y (S.lifted D p) :=
  h.carry Prod.fst (S.up p) (S.speed p k ∘ Prod.fst)
    (fun _ hm => (S.project_maps hm).1) (fun _ _ => analyticAt_fst)
    (fun _ hm => ⟨(S.up_an (S.project_maps hm).2).differentiableAt,
      S.off (subset_closure hm) (S.project_maps hm).2⟩)
    (fun _ hm => ⟨(S.speed_pos k (S.project_maps hm).2).ne', hy hm⟩)
    (fun _ hk hm => S.orbit_down hy hk hm)

open Dulac.Geometry in
theorem upper_crossing {P Q : Poly} (w : Form P Q) : Crossing w.velocity upper := by
  apply (plane_crossing (contDiff_field P Q)).carry proj embed (fun v => rate w.degree v.2.2)
    (fun _ _ => mem_univ _) (fun _ hv => analytic_proj hv.2.ne')
    (fun _ hv => ⟨(analytic_embed _).differentiableAt, embed_proj hv⟩) _ (fun _ => w.orbit_proj)
  intro v hv
  let b := rate w.degree v.2.2 • field P Q (proj v)
  let γ := fun t : ℝ => proj v + t • b
  have h0 : γ 0 = proj v := by simp [γ]
  have hd : HasDerivAt γ b 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add (proj v)
  have h' := w.deriv_embed (γ := γ) (t := 0) (by rw [h0,height_proj hv]; exact hd)
  have he := h'.unique ((analytic_embed (γ 0)).differentiableAt.hasFDerivAt.comp_hasDerivAt _ hd)
  exact ⟨rate_ne_zero _ hv.2.ne', by simpa only [h0,embed_proj hv] using he⟩

end Dulac.Surface
