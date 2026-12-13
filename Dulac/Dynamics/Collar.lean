module

public import Dulac.Dynamics.Circle
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform normal strips about a planar periodic orbit

Local normal coordinates from the inverse function theorem and the
embeddedness of a periodic orbit give a uniform strip on either side
of it. The images of the strips are connected and avoid the orbit.
-/

namespace Dulac

open Filter Set Function
open scoped Topology

/-- The signed area of the ordered pair of planar vectors. -/
def det (u v : Plane) : ℝ := u.1 * v.2 - u.2 * v.1

namespace Collar

noncomputable section

variable {X : Plane → Plane} {s : Set Plane} {γ : ℝ → Plane}

private theorem sqnorm_pos {v : Plane} (hv : v ≠ 0) : 0 < v.1 ^ 2 + v.2 ^ 2 := by
  by_cases hx : v.1 = 0
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_ne_zero (fun hy => hv (Prod.ext hx hy)))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)

def rotate : Plane →L[ℝ] Plane :=
  (-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- A frame with first vector `v` and second vector its positive quarter turn. -/
def frame (v : Plane) (hv : v ≠ 0) : Plane ≃L[ℝ] Plane :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => p.1 • v + p.2 • rotate v
      invFun := fun p => ((v.1 * p.1 + v.2 * p.2) / (v.1 ^ 2 + v.2 ^ 2),
        det v p / (v.1 ^ 2 + v.2 ^ 2))
      map_add' := by
        intro p q
        simp only [Prod.fst_add, Prod.snd_add, add_smul]
        abel
      map_smul' := by
        intro r p
        simp [smul_add, smul_smul]
      left_inv := by
        intro p
        have hn := (sqnorm_pos hv).ne'
        apply Prod.ext <;> simp [det, rotate] <;> field_simp <;> ring
      right_inv := by
        intro p
        have hn := (sqnorm_pos hv).ne'
        apply Prod.ext <;> simp [det, rotate] <;> field_simp <;> ring }

theorem frame_inv_snd (v : Plane) (hv : v ≠ 0) (w : Plane) :
    ((frame v hv).symm w).2 = det v w / (v.1 ^ 2 + v.2 ^ 2) := rfl

/-- Normal coordinates, parametrized by orbit time and signed offset. -/
def normal (X : Plane → Plane) (γ : ℝ → Plane) (p : Plane) : Plane :=
  γ p.1 + p.2 • rotate (X (γ p.1))

@[simp] theorem normal_zero (t : ℝ) : normal X γ (t, 0) = γ t := by simp [normal]

theorem continuous_normal (hX : Continuous X) (hc : Continuous γ) : Continuous (normal X γ) :=
  (hc.comp continuous_fst).add
    (continuous_snd.smul (rotate.continuous.comp (hX.comp (hc.comp continuous_fst))))

theorem derivative (hX : ContDiff ℝ 1 X) (hγ : ∀ t, HasDerivAt γ (X (γ t)) t)
    (t : ℝ) (hv : X (γ t) ≠ 0) :
    HasStrictFDerivAt (normal X γ) (frame (X (γ t)) hv : Plane →L[ℝ] Plane) (t, 0) := by
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun a => (hγ a).continuousAt
  have hs : HasStrictDerivAt γ (X (γ t)) t := hasStrictDerivAt_of_hasDerivAt_of_continuousAt
    (.of_forall hγ) (hX.continuous.comp hc).continuousAt
  have h₁ := hs.hasStrictFDerivAt.comp (t, (0 : ℝ)) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt
  have h₂ := (rotate.hasStrictFDerivAt.comp (γ t) (hX.hasStrictFDerivAt one_ne_zero)).comp
    (t, (0 : ℝ)) h₁
  have h₃ := h₁.add ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasStrictFDerivAt.smul h₂)
  refine h₃.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro p
  change _ = p.1 • X (γ t) + p.2 • rotate (X (γ t))
  simp

theorem solution_nhds {T : ℝ} (hT : 0 < T) (e : AddCircle T ≃ₜ s)
    (he : ∀ t : ℝ, (e (t : AddCircle T) : Plane) = γ t) (t : ℝ) :
    map γ (𝓝 t) = 𝓝[s] (γ t) := by
  have : Fact (0 < T) := ⟨hT⟩
  let q : ℝ → AddCircle T := (↑)
  have hq : map q (𝓝 t) = 𝓝 (q t) := (AddCircle.isLocalHomeomorph_coe T).map_nhds_eq t
  have he' : γ = Subtype.val ∘ e ∘ q := (funext he).symm
  rw [he', ← map_map, ← map_map, hq, e.map_nhds_eq, map_nhds_subtype_val]
  rfl

private theorem local_strip (hX : ContDiff ℝ 1 X) (hγ : ∀ t, HasDerivAt γ (X (γ t)) t)
    (t : ℝ) (hv : X (γ t) ≠ 0) (hn : map γ (𝓝 t) = 𝓝[s] (γ t)) :
    ∀ᶠ p in 𝓝 (t, (0 : ℝ)), normal X γ p ∈ s → p.2 = 0 := by
  have hd := derivative hX hγ t hv
  let e := hd.toOpenPartialHomeomorph (normal X γ)
  have hs : e.source ∈ 𝓝 (t, (0 : ℝ)) :=
    e.open_source.mem_nhds hd.mem_toOpenPartialHomeomorph_source
  have he : ∀ᶠ x in 𝓝 (γ t), x ∈ s → ∃ a : ℝ, (a, 0) ∈ e.source ∧ γ a = x := by
    rw [← eventually_nhdsWithin_iff, ← hn, eventually_map]
    have he' : ∀ᶠ a in 𝓝 t, (a, (0 : ℝ)) ∈ e.source :=
      (continuous_id.prodMk continuous_const).continuousAt hs
    exact he'.mono fun a ha => ⟨a, ha, rfl⟩
  have hf : Tendsto (normal X γ) (𝓝 (t, 0)) (𝓝 (γ t)) := by
    simpa using hd.continuousAt.tendsto
  filter_upwards [hs, hf.eventually he] with p hp h
  intro hmem
  obtain ⟨a, ha, heq⟩ := h hmem
  have h' : e (a, 0) = e p := (normal_zero a).trans heq
  exact congrArg Prod.snd (e.injOn hp ha h'.symm)

/-- The normal strips have a common positive width over an entire
period. This assertion only separates the strips from the curve. -/
theorem uniform_width (hX : ContDiff ℝ 1 X) (hγ : ∀ t, HasDerivAt γ (X (γ t)) t)
    (hp : ∃ T : ℝ, 0 < T ∧ Periodic γ T) (hn : ∃ a b, γ a ≠ γ b) (hs : range γ = s) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t u, |u| < ε → normal X γ (t, u) ∈ s → u = 0 := by
  have horb : IsPeriodicOrbit X s := ⟨γ, hγ, hp, hn, hs⟩
  obtain ⟨T, hT, _, e, he⟩ := solution_circle hX.locallyLipschitz hγ hp hn hs
  obtain ⟨L, hL, hper⟩ := hp
  let W := {p | normal X γ p ∈ s → p.2 = 0}
  have hW : W ∈ 𝓝ˢ (Icc 0 L) ×ˢ 𝓝 (0 : ℝ) := by
    apply isCompact_Icc.mem_nhdsSet_prod_of_forall
    intro t _
    rw [← nhds_prod_eq]
    exact local_strip hX hγ t (horb.ne_zero hX (hs ▸ mem_range_self t)) (solution_nhds hT e he t)
  obtain ⟨A, hA, B, hB, hsub⟩ := Filter.mem_prod_iff.mp hW
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hB
  refine ⟨ε, hε, fun t u hu hm => ?_⟩
  have him : γ '' Icc 0 L = range γ := by simpa using hper.image_Icc hL 0
  obtain ⟨a, ha, heq⟩ := him.symm ▸ mem_range_self t
  have hu' : u ∈ B := hball (by simpa using hu)
  have hh := hsub (show (a, u) ∈ A ×ˢ B from ⟨subset_of_mem_nhdsSet hA ha, hu'⟩)
  apply hh
  simpa only [normal, heq] using hm

/-- The normal strip associated to an interval of offsets. -/
def strip (X : Plane → Plane) (γ : ℝ → Plane) (J : Set ℝ) : Set Plane :=
  normal X γ '' (univ ×ˢ J)

theorem strip_connected (hX : Continuous X) (hc : Continuous γ)
    {J : Set ℝ} (hJ : IsPreconnected J) : IsPreconnected (strip X γ J) :=
  (isPreconnected_univ.prod hJ).image _ (continuous_normal hX hc).continuousOn

theorem strip_nhds (hX : ContDiff ℝ 1 X) (hγ : ∀ t, HasDerivAt γ (X (γ t)) t)
    (t : ℝ) (hv : X (γ t) ≠ 0) {J : Set ℝ} (hJ : J ∈ 𝓝 0) : strip X γ J ∈ 𝓝 (γ t) := by
  have hd := derivative hX hγ t hv
  have h := hd.map_nhds_eq_of_equiv
  rw [normal_zero] at h
  rw [← h, mem_map, nhds_prod_eq]
  exact mem_of_superset (prod_mem_prod univ_mem hJ) (subset_preimage_image _ _)

/-- The sign of the normal coordinate along an arc crossing the orbit. -/
theorem crossing (hX : ContDiff ℝ 1 X) (hγ : ∀ t, HasDerivAt γ (X (γ t)) t)
    {σ : ℝ → Plane} {v : Plane} {a t ε : ℝ} (hσ : HasDerivAt σ v a)
    (heq : σ a = γ t) (hv : X (γ t) ≠ 0) (hε : 0 < ε) :
    (0 < det (X (σ a)) v → ∀ᶠ b in 𝓝 a,
      (a < b → σ b ∈ strip X γ (Ioo 0 ε)) ∧ (b < a → σ b ∈ strip X γ (Ioo (-ε) 0))) ∧
    (det (X (σ a)) v < 0 → ∀ᶠ b in 𝓝 a,
      (a < b → σ b ∈ strip X γ (Ioo (-ε) 0)) ∧ (b < a → σ b ∈ strip X γ (Ioo 0 ε))) := by
  have hd := derivative hX hγ t hv
  let g := hd.localInverse (normal X γ) (frame (X (γ t)) hv) (t, 0)
  let f := fun b => (g (σ b)).2
  have he : normal X γ (t, 0) = σ a := (normal_zero t).trans heq.symm
  have h₀ : f a = 0 := by
    unfold f g
    rw [← he, hd.localInverse_apply_image]
  have hi := hd.to_localInverse.hasFDerivAt
  rw [he] at hi
  have hf : HasDerivAt f (det (X (γ t)) v / ((X (γ t)).1 ^ 2 + (X (γ t)).2 ^ 2)) a :=
    hi.snd.comp_hasDerivAt a hσ
  have he' : ∀ᶠ b in 𝓝 a, normal X γ (g (σ b)) = σ b := by
    have hr := hd.eventually_right_inverse
    rw [he] at hr
    exact hσ.continuousAt.eventually hr
  have hn : ∀ᶠ b in 𝓝 a, f b ∈ Ioo (-ε) ε :=
    hf.continuousAt (h₀.symm ▸ Ioo_mem_nhds (neg_neg_of_pos hε) hε)
  rw [heq]
  constructor
  · intro hp
    have hs := hf.tendsto_slope.eventually_const_lt (div_pos hp (sqnorm_pos hv))
    filter_upwards [he', hn, eventually_nhdsWithin_iff.mp hs] with b hbe hbn hs
    constructor
    · intro hab
      have hh := (slope_pos_iff_of_le hab.le).mp (hs hab.ne')
      rw [h₀] at hh
      exact ⟨g (σ b), ⟨mem_univ _, hh, hbn.2⟩, hbe⟩
    · intro hba
      have hh := (slope_pos_iff_of_le hba.le).mp (slope_comm f a b ▸ hs hba.ne)
      rw [h₀] at hh
      exact ⟨g (σ b), ⟨mem_univ _, hbn.1, hh⟩, hbe⟩
  · intro hp
    have hs := hf.tendsto_slope.eventually_lt_const (div_neg_of_neg_of_pos hp (sqnorm_pos hv))
    filter_upwards [he', hn, eventually_nhdsWithin_iff.mp hs] with b hbe hbn hs
    constructor
    · intro hab
      have hh := (slope_neg_iff_of_le hab.le).mp (hs hab.ne')
      rw [h₀] at hh
      exact ⟨g (σ b), ⟨mem_univ _, hbn.1, hh⟩, hbe⟩
    · intro hba
      have hh := (slope_neg_iff_of_le hba.le).mp (slope_comm f a b ▸ hs hba.ne)
      rw [h₀] at hh
      exact ⟨g (σ b), ⟨mem_univ _, hh, hbn.2⟩, hbe⟩

end
end Collar
end Dulac
