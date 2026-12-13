module

public import Dulac.Algebra.ProductSeries
public import Dulac.Algebra.SummandDomains
public import Dulac.Recovery.Naturality

@[expose] public section

/-!
# Extending a scalar core restriction to the whole projected domain

Banach-valued continuation from the projected product core proves membership
in the closed subspace of pure-power limits on *every* scalar fibre. This is
the main analytic step of Lemma 4.3.
-/

noncomputable section

open Filter Topology
open scoped NNReal BoundedContinuousFunction

namespace Dulac.Algebra

open Recovery

variable {n : ℕ}

theorem analyticAt_snoc {f : ℂ → CPoint n} {g : ℂ → ℂ} {t : ℂ}
    (hf : AnalyticAt ℂ f t) (hg : AnalyticAt ℂ g t) :
    AnalyticAt ℂ (fun z => (Fin.snoc (f z) (g z) : CPoint (n + 1))) t := by
  apply analyticAt_pi_iff.mpr
  intro i
  induction i using Fin.lastCases with
  | last => simpa using hg
  | cast i => simpa using analyticAt_pi_iff.mp hf i

/-- One bounded summand, with polynomial closure required only on the product core. -/
structure Piece (U : Set (CPoint n)) (B : Region n) (G : Grids n) where
  f : CPoint n → ℂ
  analytic : CurveAnalytic f U
  bound : ℝ
  norm_le : ∀ z ∈ U, ‖f z‖ ≤ bound
  restriction : ProductSer B G
  onCore : ∀ T : B.base, f T.val = ProductSer.point B G T restriction

namespace Piece

variable {U : Set (CPoint (n + 1))} {V : Set (CPoint n)}
  {B : Region (n + 1)} {G : Grids (n + 1)}

/-- The hypotheses on the domain of the lower-dimensional parameter. -/
structure Cylinder (B : Region (n + 1)) (U : Set (CPoint (n + 1)))
    (V : Set (CPoint n)) : Prop where
  core : B.init.base ⊆ V
  openV : IsOpen V
  connected : IsPreconnected V
  incl : ∀ x ∈ V, ∀ t ∈ (B.core (Fin.last n)).domain, Fin.snoc x t ∈ U

variable (p : Piece U B G) (h : Cylinder B U V)

theorem analytic_slice {x : CPoint n} {t : ℂ} (hm : Fin.snoc x t ∈ U) :
    AnalyticAt ℂ (fun z => p.f (Fin.snoc x z)) t :=
  p.analytic (analyticAt_snoc analyticAt_const analyticAt_id) hm

def raw (x : CPoint n) : (B.core (Fin.last n)).domain →ᵇ ℂ := by
  classical
  exact if hx : x ∈ V then BoundedContinuousFunction.ofNormedAddCommGroup
    (fun T => p.f (Fin.snoc x T.val))
    (continuous_iff_continuousAt.mpr fun T =>
      (p.analytic_slice (h.incl _ hx _ T.property)).continuousAt.comp continuous_subtype_val.continuousAt)
    p.bound (fun T => p.norm_le _ (h.incl _ hx _ T.property)) else 0

theorem raw_apply {x : CPoint n} (hx : x ∈ V) (T : (B.core (Fin.last n)).domain) :
    p.raw h x T = p.f (Fin.snoc x T.val) := by
  simp [raw, hx]

theorem bound_nonneg (h : Cylinder B U V) : 0 ≤ p.bound := by
  let x := ofR (fun i => (B.init.core i).L + 1)
  have hx : x ∈ V := h.core (B.init.real_mem fun i => lt_add_one _).1
  have ht := (B.core (Fin.last n)).real_mem (lt_add_one _)
  exact (norm_nonneg _).trans (p.norm_le _ (h.incl _ hx _ ht))

include h in
theorem analytic_eval {t : ℂ} (ht : t ∈ (B.core (Fin.last n)).domain) :
    CurveAnalytic (fun x => p.f (Fin.snoc x t)) V := by
  intro γ z hγ hz
  exact p.analytic (analyticAt_snoc hγ analyticAt_const) (h.incl _ hz _ ht)

include h in
private theorem analytic_of_eval {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : CPoint n → E} (ev : (B.core (Fin.last n)).domain → E →L[ℂ] ℂ)
    (he : Norming ev) (heq : ∀ x ∈ V, ∀ T, ev T (F x) = p.f (Fin.snoc x T.val)) :
    CurveAnalytic F V := by
  refine CurveAnalytic.of_norming (M := p.bound) he h.openV ?_ ?_
  · intro T γ t hγ ht
    apply (p.analytic_eval h T.property hγ ht).congr
    filter_upwards [hγ.continuousAt.eventually (h.openV.mem_nhds ht)] with z hz
    exact (heq _ hz _).symm
  · intro T x hx
    rw [heq _ hx]
    exact p.norm_le _ (h.incl _ hx _ T.property)

theorem analytic_raw : CurveAnalytic (p.raw h) V :=
  p.analytic_of_eval h (BoundedContinuousFunction.evalCLM ℂ)
    (fun _ _ hC he => (BoundedContinuousFunction.norm_le hC).mpr he)
    (fun _ hx T => p.raw_apply h hx T)

abbrev scalarSpace (B : Region (n + 1)) (G : Grids (n + 1)) :=
  Ser (G (Fin.last n)) (B.core (Fin.last n)) ℂ

/-- The evident scalar restriction over a point of the projected product core. -/
def onProduct (S : B.init.base) : scalarSpace B G :=
  Ser.transport (ProductSer.point B.init (Fin.init G) S) Set.Subset.rfl Set.Subset.rfl
    (ProductSer.curry B G p.restriction)

theorem raw_eq_onProduct (S : B.init.base) : p.raw h S.val = (p.onProduct S).val := by
  ext T
  rw [raw_apply _ _ (h.core S.property)]
  have he := p.onCore (ProductSer.snoc B S T)
  rw [← ProductSer.eval_curry, ProductSer.evalCurry, ContinuousLinearMap.comp_apply,
    ProductSer.head_snoc, ProductSer.last_snoc] at he
  change p.f _ = Ser.point _ _ _ T (p.onProduct S)
  rw [onProduct, Ser.point_transport]
  exact he

/-- Banach-valued identity applied to the quotient by the polynomial closure. -/
theorem raw_mem (x : CPoint n) : p.raw h x ∈ scalarSpace B G := by
  by_cases hx : x ∈ V
  · let y := ofR (fun i => (B.init.core i).L + 1)
    have hy : y ∈ B.init.base := (B.init.real_mem fun i => lt_add_one _).1
    refine CurveAnalytic.mem_submodule (p.analytic_raw h) h.openV h.connected
      (scalarSpace B G) isClosed_closure (h.core hy) ?_ x hx
    filter_upwards [B.init.isOpen_base.mem_nhds hy] with z hz
    rw [p.raw_eq_onProduct h ⟨z, hz⟩]
    exact (p.onProduct _).property
  · simp [raw, hx]

/-- Every slice lies in the scalar pure-core closure. -/
def slice (x : CPoint n) : scalarSpace B G := ⟨p.raw h x, p.raw_mem h x⟩

theorem point_slice {x : CPoint n} (hx : x ∈ V) (T : (B.core (Fin.last n)).domain) :
    Ser.point _ _ _ T (p.slice h x) = p.f (Fin.snoc x T.val) :=
  p.raw_apply h hx T

theorem norm_slice {x : CPoint n} (hx : x ∈ V) : ‖p.slice h x‖ ≤ p.bound := by
  apply (BoundedContinuousFunction.norm_le (p.bound_nonneg h)).mpr
  intro T
  change ‖p.raw h x T‖ ≤ _
  rw [raw_apply _ _ hx]
  exact p.norm_le _ (h.incl _ hx _ T.property)

theorem analytic_slices : CurveAnalytic (p.slice h) V :=
  p.analytic_of_eval h (Ser.point _ _ _)
    (fun _ _ hC he => (BoundedContinuousFunction.norm_le hC).mpr he)
    (fun _ hx T => p.point_slice h hx T)

/-- Independent coefficient function at order `a`. -/
def coeff (a : ℝ) (x : CPoint n) : ℂ := Ser.coeff _ _ ℂ a (p.slice h x)

theorem analytic_coeff (a : ℝ) : CurveAnalytic (p.coeff h a) V :=
  CurveAnalytic.linear (p.analytic_slices h) (Ser.coeff _ _ ℂ a)

theorem coeff_onCore (a : ℝ) (S : B.init.base) :
    p.coeff h a S.val = ProductSer.point _ _ S (ProductSer.coeff B G a p.restriction) := by
  have he : p.slice h S.val = p.onProduct S := Subtype.ext (p.raw_eq_onProduct h S)
  rw [coeff, he, onProduct, Ser.coeff_transport]
  rfl

end Piece
end Dulac.Algebra
