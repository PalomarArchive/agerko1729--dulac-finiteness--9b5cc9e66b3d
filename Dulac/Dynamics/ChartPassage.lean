module

public import Dulac.Dynamics.LocalWords
public import Dulac.Dynamics.GateMap
public import Dulac.Surface.Crossing

@[expose] public section

/-!
# Local passages in the analytic vertex chart

The phase space can have a boundary. A selected physical arc in an
open chart nevertheless admits perturbations which stay physical
for the whole duration of that arc.
-/

namespace Dulac.Surface

open Set Function Filter TopologicalSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : E → E} {D U : Set E} {p x y : E} {W : Set Plane} {B : Patch D p}

theorem SectionAt.independent {S : Set E} (A : SectionAt X D S x) :
    Independent (X x) (deriv A.arc 0) := by
  have hg : A.height ∘ A.arc =ᶠ[𝓝 0] fun _ => A.height x :=
    A.maps.mono fun t ht => A.on_level _ ht.1
  have hk : A.coord ∘ A.arc =ᶠ[𝓝 0] id := A.maps.mono fun _ ht => ht.2.1
  have h₀ : fderiv ℝ A.height x (deriv A.arc 0) = 0 := by
    have hd := (A.height_an.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      A.arc_an.differentiableAt.hasDerivAt A.base.symm)
    exact hd.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq hg)
  have h₁ : fderiv ℝ A.coord x (deriv A.arc 0) = 1 := by
    have hd := (A.coord_an.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      A.arc_an.differentiableAt.hasDerivAt A.base.symm)
    exact hd.unique ((hasDerivAt_id _).congr_of_eventuallyEq hk)
  intro c d he
  have hh := congrArg (fderiv ℝ A.height x) he
  simp only [map_smul,smul_eq_mul,h₀,mul_zero] at hh
  have hc := (mul_eq_zero.mp hh).resolve_right A.tr
  have hk' := congrArg (fderiv ℝ A.coord x) he
  simp only [map_smul,smul_eq_mul,h₁,mul_one,hc,zero_mul] at hk'
  exact ⟨hc,hk'.symm⟩

namespace Patch

/-- An ambient open neighbourhood with model coordinates in W. -/
structure Window (B : Patch D p) (X : E → E) (W : Set Plane) (U : Set E) : Prop where
  isOpen : IsOpen U
  mem : p ∈ U
  sub : MapsTo B.coord U W
  coord : ∀ x ∈ U, AnalyticAt ℝ B.coord x
  lift : ∀ x ∈ U, AnalyticAt ℝ B.lift (B.coord x)
  field : ∀ x ∈ U, AnalyticAt ℝ B.model (B.coord x)
  left : ∀ x ∈ U, x ∈ closure D → B.lift (B.coord x) = x
  right : ∀ x ∈ U, ∀ᶠ v in 𝓝 (B.coord x), B.coord (B.lift v) = v
  physical : ∀ x ∈ U, x ∈ D → B.lift ⁻¹' D ∈ 𝓝 (B.coord x)
  vector : ∀ x ∈ U, x ∈ closure D → X x = B.vector x
  push : ∀ x ∈ U, x ∈ closure D → fderiv ℝ B.coord x (X x) = B.model (B.coord x)

variable [CompleteSpace E]

theorem exists_window (B : Patch D p) (hm : B.Models X) (hW : W ∈ 𝓝 0) :
    ∃ U, B.Window X W U := by
  obtain ⟨U,hu,ho,hp⟩ := mem_nhds_iff.mp ((B.ct.eventually hW).and (B.ac.eventually_analyticAt.and
    ((B.ct.eventually B.al.eventually_analyticAt).and ((B.ct.eventually B.analytic_model.eventually_analyticAt).and
    (B.lc.and ((B.ct.eventually B.cl.eventually_nhds).and ((B.ct.eventually B.interior).and
    (hm.and (B.push hm)))))))))
  refine ⟨U,ho,hp,fun _ hx => (hu hx).1, fun _ hx => (hu hx).2.1,
    fun _ hx => (hu hx).2.2.1,fun _ hx => (hu hx).2.2.2.1,fun _ hx => (hu hx).2.2.2.2.1,
    fun _ hx => (hu hx).2.2.2.2.2.1,?_,fun _ hx => (hu hx).2.2.2.2.2.2.2.1,
    fun _ hx => (hu hx).2.2.2.2.2.2.2.2⟩
  intro x hx hD
  have he := (hu hx).2.2.2.2.1 (subset_closure hD)
  exact (hu hx).2.2.2.2.2.2.1 (he.symm ▸ hD)

namespace Window

variable (J : B.Window X W U)

include J

omit [CompleteSpace E] in
theorem runs (h : Runs X (D ∩ U) x y) : Runs B.model W (B.coord x) (B.coord y) :=
  h.image (fun _ hz => J.sub hz.2) (fun z hz =>
    ⟨_,(J.coord z hz.2).differentiableAt.hasFDerivAt,J.push z hz.2 (subset_closure hz.1)⟩)

omit [CompleteSpace E] in
theorem approaches {γ : ℝ → E} {l : Filter ℝ} (ht : Tendsto γ l (𝓝 p))
    (hd : ∀ t, HasDerivAt γ (X (γ t)) t) (hm : ∀ t, γ t ∈ closure D)
    (hn : ∀ t, X (γ t) ≠ 0) : Approaches B.model l (B.coord ∘ γ) := by
  refine ⟨B.ct.comp ht,?_⟩
  filter_upwards [ht (J.isOpen.mem_nhds J.mem)] with t h
  refine ⟨((J.coord _ h).differentiableAt.hasFDerivAt.comp_hasDerivAt t (hd t)).congr_deriv
    (J.push _ h (hm t)),fun hz => hn t ?_⟩
  change B.model (B.coord (γ t)) = 0 at hz
  rw [J.vector _ h (hm t),Patch.vector,hz,map_zero]

omit [CompleteSpace E] in
theorem transverse {K : ℕ → NonemptyCompacts E} (A : Gate X D K x)
    (hK : ∀ i, (K i : Set E) ⊆ D) (hx : x ∈ U) (hx' : x ∈ closure D) :
    TransverseArc B.model (B.coord ∘ A.chart.arc) := by
  let σ := B.coord ∘ A.chart.arc
  have he : σ 0 = B.coord x := congrArg B.coord A.chart.base
  have ha : AnalyticAt ℝ σ 0 := (J.coord x hx).comp_of_eq A.chart.arc_an A.chart.base
  have hl : B.lift ∘ σ =ᶠ[𝓝 0] A.chart.arc := by
    apply A.identity ((J.lift x hx).comp_of_eq ha he) A.chart.arc_an
    filter_upwards [A.visits.filter_mono selected_le,
      (A.converges.mono_left selected_le) (J.isOpen.mem_nhds hx)] with i hi hu
    exact J.left _ hu (subset_closure (hK i hi.1))
  have hd : fderiv ℝ B.lift (B.coord x) (deriv σ 0) = deriv A.chart.arc 0 := by
    have h := (J.lift x hx).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      ha.differentiableAt.hasDerivAt he.symm
    exact h.unique (A.chart.arc_an.differentiableAt.hasDerivAt.congr_of_eventuallyEq hl)
  refine ⟨ha,(independent_det _ _).mp ?_⟩
  change Independent (B.model (σ 0)) (deriv σ 0)
  rw [he]
  intro c d heq
  apply A.chart.independent c d
  rw [J.vector x hx hx',Patch.vector,← hd,← map_smul,← map_smul,heq]

/-- Perturb a confined passage between two physical gates, with
a prescribed final level. The same endpoint function works for
every open neighbourhood of the original arc. -/
theorem perturb {N : Set E} {σ : ℝ → E} {a : ℝ} (hσ : AnalyticAt ℝ σ a)
    (h : Runs X ((D ∩ U) ∩ N) (σ a) y) {g : E → ℝ} (hg : AnalyticAt ℝ g y)
    (htr : fderiv ℝ g y (X y) ≠ 0) :
    ∃ f : ℝ → E, AnalyticAt ℝ f a ∧ f a = y ∧
      ∀ V, IsOpen V → N ⊆ V → ∀ᶠ b in 𝓝 a, σ b ∈ D →
        g (f b) = g y ∧ Runs X ((D ∩ U) ∩ V) (σ b) (f b) := by
  have hu := h.start.1.2
  have hv := h.stop.1.2
  have hv' := subset_closure h.stop.1.1
  have hy := J.left y hv hv'
  obtain ⟨T,γ,hT,h₀,h₁,hsol⟩ := h
  let η := B.coord ∘ γ
  have hη₁ : η T = B.coord y := congrArg _ h₁
  have hsol' : ∀ t ∈ Icc 0 T, HasDerivAt η (B.model (η t)) t := by
    intro t ht
    obtain ⟨hd,⟨hm,hu⟩,_⟩ := hsol t ht
    exact ((J.coord _ hu).differentiableAt.hasFDerivAt.comp_hasDerivAt t hd).congr_deriv
      (J.push _ hu (subset_closure hm))
  have hγ : ∀ t ∈ Icc 0 T, AnalyticAt ℝ B.model (η t) :=
    fun t ht => J.field _ (hsol t ht).2.1.2
  have htg : AnalyticAt ℝ (g ∘ B.lift) (η T) := by
    rw [hη₁]
    exact hg.comp_of_eq (J.lift y hv) hy
  have htr' : fderiv ℝ (g ∘ B.lift) (η T) (B.model (η T)) ≠ 0 := by
    rw [hη₁, fderiv_comp _ (hy.symm ▸ hg.differentiableAt) (J.lift y hv).differentiableAt,
      ContinuousLinearMap.comp_apply,hy,← Patch.vector,← J.vector y hv hv']
    exact htr
  obtain ⟨ψ,τ,ht,he,hreg⟩ := analytic_passage hT hsol' hγ
    ((J.coord _ hu).comp hσ) (congrArg B.coord h₀.symm) htg htr'
  let v := fun b => ψ (b,τ b)
  let f := B.lift ∘ v
  have he' : v a = B.coord y := by simp only [v,ht,he T (right_mem_Icc.mpr hT.le),hη₁]
  have hf : AnalyticAt ℝ f a := (J.lift y hv).comp_of_eq hreg.self_of_nhds.1.endpoint he'
  refine ⟨f,hf,(congrArg B.lift he').trans hy,fun V ho hn => ?_⟩
  let R := {z | AnalyticAt ℝ B.lift z ∧ B.coord (B.lift z) = z ∧ B.lift z ∈ (D ∩ U) ∩ V}
  have hR (z : E) (hz : z ∈ (D ∩ U) ∩ N) : B.coord z ∈ _root_.interior R := by
    obtain ⟨⟨hd,hm⟩,hmem⟩ := hz
    have hL := J.lift z hm
    have hN : U ∩ V ∈ 𝓝 (B.lift (B.coord z)) := by
      rw [J.left z hm (subset_closure hd)]
      exact (J.isOpen.inter ho).mem_nhds ⟨hm,hn hmem⟩
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hL.eventually_analyticAt,J.right z hm,J.physical z hm hd,hL.continuousAt hN]
      with v hv hc hd' hm'
    exact ⟨hv,hc,⟨hd',hm'.1⟩,hm'.2⟩
  have hnear := hreg.self_of_nhds.1.eventually_subset isOpen_interior
    (show ∀ t ∈ Icc 0 (τ a), ψ (a,t) ∈ _root_.interior R by
      rw [ht]
      intro t ht'
      rw [he t ht']
      exact hR _ (hsol t ht').2)
  filter_upwards [hreg,hnear,hσ.continuousAt (J.isOpen.mem_nhds hu)] with b hb hr hu' hm
  have he'' : g (f b) = g y := by simpa only [comp_apply,hη₁,hy,f,v] using hb.2
  refine ⟨he'',τ b,fun t => B.lift (ψ (b,t)),hb.1.pos,?_,rfl,?_⟩
  · exact (congrArg B.lift hb.1.start).trans (J.left _ hu' (subset_closure hm))
  intro t ht'
  obtain ⟨ha,heq,hmem⟩ := interior_subset (hr t ht')
  refine ⟨?_,hmem⟩
  rw [J.vector _ hmem.1.2 (subset_closure hmem.1.1),Patch.vector,heq]
  exact ha.differentiableAt.hasFDerivAt.comp_hasDerivAt t (hb.1.ode t ht')

end Window
end Patch
end Dulac.Surface
