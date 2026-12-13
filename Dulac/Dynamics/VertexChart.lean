module

public import Dulac.Dynamics.VertexTail
public import Dulac.Dynamics.Nontrapping

@[expose] public section

/-!
# Local charts for elementary singularities

Only the physical phase space needs to embed into the plane. The
coordinate function may be defined on a larger ambient neighbourhood.
Shrinking the chart to a closed neighbourhood allows us to control
small coordinate discs on every compact subset of the phase space.
-/

namespace Dulac.Vertex

open Set Filter Function
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : E → E} {C : Set E} {p : E} {γ : ℝ → E}

theorem radius_continuous (x : Plane) : Continuous (radius x) :=
  ((continuous_fst.sub continuous_const).pow 2).add ((continuous_snd.sub continuous_const).pow 2)

@[simp] theorem radius_self (x : Plane) : radius x x = 0 := by simp [radius]

theorem radius_pos {x y : Plane} (h : y ≠ x) : 0 < radius x y := by
  by_cases h₁ : y.1 = x.1
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero
      (sub_ne_zero.mpr (fun h₂ => h (Prod.ext h₁ h₂))))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h₁)) (sq_nonneg _)

/-- Local chart pushing velocities forward to those of a planar field. -/
structure Chart (X : E → E) (C : Set E) (p : E) where
  mem : p ∈ C
  domain : Set E
  nhds : domain ∈ 𝓝 p
  closed : IsClosed domain
  coord : E → Plane
  field : Plane → Plane
  smooth : ContDiffAt ℝ 1 field (coord p)
  inj : InjOn coord (C ∩ domain)
  push : ∀ y ∈ C ∩ domain, ∃ L : E →L[ℝ] Plane,
    HasFDerivAt coord L y ∧ L (X y) = field (coord y)

namespace Chart

variable (B : Chart X C p)

theorem mem' : p ∈ C ∩ B.domain := ⟨B.mem, mem_of_mem_nhds B.nhds⟩

theorem continuousAt {x : E} (hx : x ∈ C ∩ B.domain) : ContinuousAt B.coord x :=
  (B.push x hx).choose_spec.1.continuousAt

theorem eq_zero (h : X p = 0) : B.field (B.coord p) = 0 := by
  obtain ⟨L, _, he⟩ := B.push p B.mem'
  rw [← he, h, map_zero]

/-- Squared radial coordinate on the chart. Values outside the chart
are immaterial for discs of squared radius less than one. -/
noncomputable def scale (y : E) : ℝ := by
  classical
  exact if y ∈ B.domain then radius (B.coord p) (B.coord y) else 1

theorem scale_of_mem {y : E} (hy : y ∈ B.domain) :
    B.scale y = radius (B.coord p) (B.coord y) := ite_eq_left hy

@[simp] theorem scale_self : B.scale p = 0 := by
  rw [B.scale_of_mem B.mem'.2, radius_self]

theorem scale_pos {y : E} (hy : y ∈ C) (hne : y ≠ p) : 0 < B.scale y := by
  by_cases h : y ∈ B.domain
  · rw [B.scale_of_mem h]
    exact radius_pos (fun he => hne (B.inj ⟨hy, h⟩ B.mem' he))
  · simp [scale, h]

theorem scale_continuousAt : ContinuousAt B.scale p := by
  apply ((radius_continuous _).continuousAt.comp (B.continuousAt B.mem')).congr_of_eventuallyEq
  exact eventually_of_mem B.nhds fun _ hy => B.scale_of_mem hy

/-- Compact sets missing the centre avoid all sufficiently small closed discs. -/
theorem avoids {K : Set E} (hk : IsCompact K) (hsub : K ⊆ C) (hn : p ∉ K) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ y ∈ K, r < B.scale y := by
  have hc : ContinuousOn B.scale (K ∩ B.domain) := by
    apply ContinuousOn.congr
      ((radius_continuous _).comp_continuousOn (show ContinuousOn B.coord _ from
        fun _ hy => (B.continuousAt ⟨hsub hy.1, hy.2⟩).continuousWithinAt))
    exact fun _ hy => B.scale_of_mem hy.2
  have he : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ y ∈ K ∩ B.domain, r < B.scale y := by
    by_cases hne : (K ∩ B.domain).Nonempty
    · obtain ⟨m, hm, hmin⟩ := (hk.inter_right B.closed).exists_isMinOn hne hc
      have hpos := B.scale_pos (hsub hm.1) (fun he => hn (he ▸ hm.1))
      exact eventually_of_mem (Iio_mem_nhds hpos) fun _ hr _ hy => hr.trans_le (hmin hy)
    · exact .of_forall fun _ y hy => (hne ⟨y, hy⟩).elim
  filter_upwards [he, Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with r hr hr' y hy
  by_cases hm : y ∈ B.domain
  · exact hr y ⟨hy,hm⟩
  · simpa [scale, hm] using hr'

/-- In a compact phase space the coordinate discs shrink to their centre. -/
theorem shrink (hC : IsCompact C) {U : Set E} (hU : U ∈ 𝓝 p) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ y ∈ C, B.scale y ≤ r → y ∈ U := by
  have hk : IsCompact (C ∩ (interior U)ᶜ) := hC.inter_right isOpen_interior.isClosed_compl
  have hn : p ∉ C ∩ (interior U)ᶜ := fun hm => hm.2 (mem_interior_iff_mem_nhds.mpr hU)
  filter_upwards [B.avoids hk inter_subset_left hn] with r hr y hy hs
  by_contra h
  exact hs.not_gt (hr _ ⟨hy, fun hm => h (interior_subset hm)⟩)

def Diagonal : Prop := ∃ a b : ℝ, ((0 < a ∧ b < a) ∨ (a < 0 ∧ a < b)) ∧
  ∀ v, fderiv ℝ B.field (B.coord p) v = (a * v.1, b * v.2)

theorem cone (h : B.Diagonal) : HasConeChart X C p := by
  obtain ⟨a, b, hab, hD⟩ := h
  exact hasConeChart_of_diagonal B.nhds (B.continuousAt B.mem') B.inj B.push
    (B.smooth.hasStrictFDerivAt (by simp)) hD hab

theorem coord_deriv {t : ℝ} (ht : γ t ∈ C ∩ B.domain) (hd : HasDerivAt γ (X (γ t)) t) :
    HasDerivAt (B.coord ∘ γ) (B.field (B.coord (γ t))) t := by
  obtain ⟨L, hL, he⟩ := B.push _ ht
  rw [← he]
  exact hL.comp_hasDerivAt t hd

theorem scale_deriv {t : ℝ} (ht : γ t ∈ C ∩ interior B.domain) (hd : HasDerivAt γ (X (γ t)) t) :
    HasDerivAt (B.scale ∘ γ)
      (radial (B.coord p) (B.coord (γ t)) (B.field (B.coord (γ t)))) t := by
  apply (radius_deriv (B.coord_deriv ⟨ht.1, interior_subset ht.2⟩ hd)).congr_of_eventuallyEq
  filter_upwards [hd.continuousAt (mem_interior_iff_mem_nhds.mp ht.2)] with s hs
  exact B.scale_of_mem hs

/-- A regular arc cannot become stationary in a locally Lipschitz
chart field. Local uniqueness and chart injectivity would make the
original solution locally constant. -/
theorem regular {t : ℝ} (hd : ∀ t, HasDerivAt γ (X (γ t)) t) (hm : ∀ t, γ t ∈ C)
    (ht : γ t ∈ interior B.domain) (hn : X (γ t) ≠ 0)
    (hs : ContDiffAt ℝ 1 B.field (B.coord (γ t))) : B.field (B.coord (γ t)) ≠ 0 := by
  intro hz
  obtain ⟨k, U, hU, hL⟩ := hs.exists_lipschitzOnWith
  have hmem : γ t ∈ C ∩ B.domain := ⟨hm t, interior_subset ht⟩
  have he : ∀ᶠ s in 𝓝 t, γ s ∈ C ∩ B.domain :=
    ((hd t).continuousAt.tendsto.eventually (mem_interior_iff_mem_nhds.mp ht)).mono
      fun s hy => ⟨hm s, hy⟩
  have hloc : ∀ᶠ s in 𝓝 t, B.coord (γ s) ∈ U := (B.coord_deriv hmem (hd t)).continuousAt hU
  have hconst : B.coord ∘ γ =ᶠ[𝓝 t] (fun _ => B.coord (γ t)) := by
    refine ODE_solution_unique_of_eventually (v := fun _ => B.field) (s := fun _ => U)
      (.of_forall fun _ => hL) ?_ ?_ rfl
    · exact (he.and hloc).mono fun s h => ⟨B.coord_deriv h.1 (hd s), h.2⟩
    · exact .of_forall fun s => ⟨by rw [hz]; exact hasDerivAt_const s _, mem_of_mem_nhds hU⟩
  have heq : γ =ᶠ[𝓝 t] (fun _ => γ t) :=
    (he.and hconst).mono fun _ h => B.inj h.1 hmem h.2
  exact hn ((hd t).unique ((hasDerivAt_const t _).congr_of_eventuallyEq heq))

private theorem eventually_diagram {l : Filter ℝ} (ht : Tendsto γ l (𝓝 p))
    (hd : ∀ t, HasDerivAt γ (X (γ t)) t) (hm : ∀ t, γ t ∈ C) (hn : ∀ t, X (γ t) ≠ 0) :
    ∀ᶠ t in l, HasDerivAt (B.coord ∘ γ) (B.field (B.coord (γ t))) t ∧
      B.field (B.coord (γ t)) ≠ 0 := by
  have hc := (B.continuousAt B.mem').tendsto.comp ht
  filter_upwards [ht (interior_mem_nhds.mpr B.nhds), hc.eventually (B.smooth.eventually (by simp))]
    with t hmem hs
  exact ⟨B.coord_deriv ⟨hm t, interior_subset hmem⟩ (hd t), B.regular hd hm hmem (hn t) hs⟩

theorem inward (h : B.Diagonal) (ht : Tendsto γ atTop (𝓝 p))
    (hd : ∀ t, HasDerivAt γ (X (γ t)) t) (hm : ∀ t, γ t ∈ C) (hn : ∀ t, X (γ t) ≠ 0) :
    ∀ᶠ t in atTop, deriv (B.scale ∘ γ) t < 0 := by
  obtain ⟨a, b, hab, hD⟩ := h
  have hne : a ≠ b := hab.elim (fun h => h.2.ne') (fun h => h.2.ne)
  have hr := radial_neg B.smooth hD hne ((B.continuousAt B.mem').tendsto.comp ht)
    (B.eventually_diagram ht hd hm hn)
  filter_upwards [ht (interior_mem_nhds.mpr B.nhds), hr] with t ht' hneg
  rw [(B.scale_deriv ⟨hm t, ht'⟩ (hd t)).deriv]
  exact hneg

theorem outward (h : B.Diagonal) (ht : Tendsto γ atBot (𝓝 p))
    (hd : ∀ t, HasDerivAt γ (X (γ t)) t) (hm : ∀ t, γ t ∈ C) (hn : ∀ t, X (γ t) ≠ 0) :
    ∀ᶠ t in atBot, 0 < deriv (B.scale ∘ γ) t := by
  obtain ⟨a, b, hab, hD⟩ := h
  have hne : a ≠ b := hab.elim (fun h => h.2.ne') (fun h => h.2.ne)
  have hr := radial_pos B.smooth hD hne ((B.continuousAt B.mem').tendsto.comp ht)
    (B.eventually_diagram ht hd hm hn)
  filter_upwards [ht (interior_mem_nhds.mpr B.nhds), hr] with t ht' hpos
  rw [(B.scale_deriv ⟨hm t, ht'⟩ (hd t)).deriv]
  exact hpos

end Chart
end Dulac.Vertex
