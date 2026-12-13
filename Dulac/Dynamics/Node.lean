module

public import Dulac.Dynamics.Triangular
public import Dulac.Dynamics.Hausdorff

@[expose] public section

/-!
# Exclusion of nodal vertices

After a linear rescaling, the radial derivative in the local chart
cannot vanish near a triangular zero with same-sign eigenvalues.
A periodic orbit entering a sufficiently small disc would attain
a positive local radial minimum in the chart.
-/

namespace Dulac.Vertex

open Set Filter Function TopologicalSpace
open scoped Topology NNReal

private theorem nodal_estimate {a b c k x y u v : ℝ} (hab : 0 < a*b)
    (hk : 0 < k) (ha : k ≤ |a|) (hb : k ≤ |b|) (hc : |c| ≤ k/4)
    (hn : x ≠ 0 ∨ y ≠ 0)
    (hu : |u - a*x| ≤ k/4 * max |x| |y|)
    (hv : |v - (c*x + b*y)| ≤ k/4 * max |x| |y|) :
    x*u + y*v ≠ 0 := by
  let R := max |x| |y|
  have hx : |x| ≤ R := le_max_left _ _
  have hy : |y| ≤ R := le_max_right _ _
  have hR : 0 < R := hn.elim (fun h => (abs_pos.mpr h).trans_le hx) (fun h => (abs_pos.mpr h).trans_le hy)
  have heq : |a*x^2 + b*y^2| = |a| * x^2 + |b| * y^2 := by
    rcases mul_pos_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [abs_of_nonneg (add_nonneg (mul_nonneg ha.le (sq_nonneg _))
        (mul_nonneg hb.le (sq_nonneg _))), abs_of_pos ha, abs_of_pos hb]
    · rw [abs_of_nonpos (add_nonpos (mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg _))
        (mul_nonpos_of_nonpos_of_nonneg hb.le (sq_nonneg _))), abs_of_neg ha, abs_of_neg hb]
      ring
  have hsum : R^2 ≤ x^2 + y^2 := by
    unfold R
    rcases max_choice |x| |y| with he | he <;> rw [he, sq_abs] <;> nlinarith
  have hl : k * R^2 ≤ |a*x^2 + b*y^2| := by
    rw [heq]
    refine (mul_le_mul_of_nonneg_left hsum hk.le).trans ?_
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
  intro he
  have hu' : |a*x^2 + b*y^2| ≤ 3/4 * (k * R^2) := by
    calc
      _ = |x*(u-a*x) + y*(v-(c*x+b*y)) + c*x*y| := by
        rw [← abs_neg]
        congr 1
        linarith
      _ ≤ |x*(u-a*x)| + |y*(v-(c*x+b*y))| + |c*x*y| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ R * (k/4 * R) + R * (k/4 * R) + (k/4)*R*R := by
        simp only [abs_mul]
        exact add_le_add (add_le_add (mul_le_mul hx hu (abs_nonneg _) hR.le)
          (mul_le_mul hy hv (abs_nonneg _) hR.le))
          (mul_le_mul (mul_le_mul hc hx (abs_nonneg _) (by positivity))
            hy (abs_nonneg _) (by positivity))
      _ = _ := by ring
  linarith [mul_pos hk (sq_pos_of_pos hR)]

private theorem radial_node {Y : Plane → Plane} {x : Plane} (hs : ContDiffAt ℝ 1 Y x)
    (hz : Y x = 0) {a b c : ℝ} (hab : 0 < a*b) (hc : |c| ≤ min |a| |b| / 4)
    (hD : ∀ v, fderiv ℝ Y x v = (a*v.1, c*v.1+b*v.2)) :
    ∀ᶠ y in 𝓝 x, y ≠ x → radial x y (Y y) ≠ 0 := by
  let k := min |a| |b|
  have hk : 0 < k := lt_min (abs_pos.mpr (left_ne_zero_of_mul hab.ne'))
    (abs_pos.mpr (right_ne_zero_of_mul hab.ne'))
  have hpos : 0 < k/4 := by positivity
  let K : ℝ≥0 := ⟨k/4, hpos.le⟩
  obtain ⟨U, hU, he⟩ := (hs.hasStrictFDerivAt (by simp)).approximates_deriv_on_nhds
    (c := K) (Or.inr hpos)
  filter_upwards [hU] with y hy hn
  have he' := he y hy x (mem_of_mem_nhds hU)
  simp only [hz, sub_zero, hD, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
    Real.norm_eq_abs, max_le_iff] at he'
  have hn' : y.1 - x.1 ≠ 0 ∨ y.2 - x.2 ≠ 0 := by
    by_contra! h
    exact hn (Prod.ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2))
  exact mul_ne_zero two_ne_zero (nodal_estimate hab hk (min_le_left _ _) (min_le_right _ _)
    hc hn' he'.1 he'.2)

namespace Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : E → E} {C : Set E} {p : E} (B : Chart X C p)

theorem excludes_of_radial (hX : LocallyLipschitz X) (hC : IsCompact C) (hz : X p = 0)
    (hr : ∀ᶠ u in 𝓝 (B.coord p), u ≠ B.coord p → radial (B.coord p) u (B.field u) ≠ 0) :
    ∀ᶠ x in 𝓝 p, ∀ s, IsPeriodicOrbit X s → s ⊆ C → x ∉ s := by
  obtain ⟨r, hsh, hr'⟩ :=
    (((B.shrink hC (inter_mem (interior_mem_nhds.mpr B.nhds)
      ((B.continuousAt B.mem') hr))).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi 0))).exists
  have he : ∀ᶠ y in 𝓝 p, B.scale y < r :=
    B.scale_continuousAt (Iio_mem_nhds (by simpa using hr'))
  filter_upwards [he, B.nhds] with x hx hx' s hs hsub hxs
  have hco : ContinuousOn B.scale (s ∩ B.domain) := by
    apply ContinuousOn.congr
      ((radius_continuous _).comp_continuousOn (show ContinuousOn B.coord _ from
        fun _ hy => (B.continuousAt ⟨hsub hy.1, hy.2⟩).continuousWithinAt))
    exact fun _ hy => B.scale_of_mem hy.2
  obtain ⟨m, hm, hmin⟩ := (hs.isCompact.inter_right B.closed).exists_isMinOn ⟨x, hxs, hx'⟩ hco
  obtain ⟨hmi, hm'⟩ := hsh m (hsub hm.1) ((hmin ⟨hxs, hx'⟩).trans hx.le)
  obtain ⟨γ, hd, _, hn, heq⟩ := hs
  obtain ⟨t, ht⟩ := heq.symm ▸ hm.1
  have hne : m ≠ p := fun he => solution_regular hX hd hn t (by rw [ht, he, hz])
  have hd' := B.scale_deriv (t := t) (by rw [ht]; exact ⟨hsub hm.1, hmi⟩) (hd t)
  have hloc : IsLocalMin (B.scale ∘ γ) t := by
    filter_upwards [(hd t).continuousAt (ht.symm ▸ mem_interior_iff_mem_nhds.mp hmi)] with u hu
    change B.scale (γ t) ≤ B.scale (γ u)
    rw [ht]
    exact hmin ⟨heq ▸ mem_range_self u, hu⟩
  have hzero := hloc.hasDerivAt_eq_zero hd'
  rw [ht] at hzero
  exact hm' (fun he => hne (B.inj ⟨hsub hm.1,hm.2⟩ B.mem' he)) hzero

theorem excludes_node (hX : LocallyLipschitz X) (hC : IsCompact C) (hz : X p = 0)
    {a b c : ℝ} (hab : 0 < a*b)
    (hD : ∀ v, fderiv ℝ B.field (B.coord p) v = (a*v.1,c*v.1+b*v.2)) :
    ∀ᶠ x in 𝓝 p, ∀ s, IsPeriodicOrbit X s → s ⊆ C → x ∉ s := by
  let k := min |a| |b|
  have hk : 0 < k := lt_min (abs_pos.mpr (left_ne_zero_of_mul hab.ne'))
    (abs_pos.mpr (right_ne_zero_of_mul hab.ne'))
  let s := (k/4) / (|c|+1)
  have hs : 0 < s := div_pos (by positivity) (by positivity)
  have hc : |s*c| ≤ k/4 := by
    rw [abs_mul, abs_of_pos hs]
    calc
      _ ≤ s * (|c|+1) := mul_le_mul_of_nonneg_left (by linarith) hs.le
      _ = _ := div_mul_cancel₀ _ (by positivity)
  let D := B.rechart (shear 0 s hs.ne')
  apply D.excludes_of_radial hX hC hz
  apply radial_node D.smooth (D.eq_zero hz) hab hc
  intro v
  simpa only [mul_zero, zero_add] using B.shear_differential hD 0 s hs.ne' v

/-- A triangular point approached by periodic trajectories admits
a linear change of coordinates with a saddle or saddle-node
differential. -/
theorem saddle_at_limit (hX : LocallyLipschitz X) (hC : IsCompact C) (hz : X p = 0)
    {K : ℕ → NonemptyCompacts E} {G : NonemptyCompacts E} (ht : Tendsto K atTop (𝓝 G))
    (hp : ∀ i, IsPeriodicOrbit X (K i)) (hm : ∀ i, (K i : Set E) ⊆ C) (hx : p ∈ G)
    (htri : B.Triangular) :
    ∃ L : Plane ≃L[ℝ] Plane, (B.rechart L).SaddleDiagonal := by
  obtain ⟨a, b, c, hn, hD⟩ := htri
  apply B.saddle_of_triangular hD hn
  by_contra! h
  obtain ⟨z, hmem, hlim⟩ := (Hausdorff.mem_iff ht).mp hx
  obtain ⟨i, hi⟩ := (hlim.eventually (B.excludes_node hX hC hz h hD)).exists
  exact hi _ (hp i) (hm i) (hmem i)

end Chart
end Dulac.Vertex
