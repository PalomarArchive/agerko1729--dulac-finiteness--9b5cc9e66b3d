module

public import Dulac.Summability.BoundedSolution

@[expose] public section

/-!
# The resonant estimate

On the fixed wedge, the bound for a derivative gives a bound
for its primitive with zero trace by radial integration.
-/

noncomputable section

open Filter Topology Set

namespace Dulac.Summability.Domain

variable (A : Domain)

theorem shrink_common {x : ℂ} (hx : x ∈ A.common) {t : ℝ} (h : t ∈ Ioc 0 1) :
    (t : ℂ) * x ∈ A.common := by
  have he (b : ℝ) : proj b (A.coord ((t : ℂ) * x)) = proj b (A.coord x) * (t ^ A.k)⁻¹ := by
    rw [coord, mul_pow, mul_inv, mul_comm, ← Complex.ofReal_pow, ← Complex.ofReal_inv, proj_mul_real]
    rfl
  have hh (b : ℝ) (hx : A.L < proj b (A.coord x)) : A.L < proj b (A.coord ((t : ℂ) * x)) := by
    rw [he]
    exact hx.trans_le (le_mul_of_one_le_right (A.Lpos.trans hx).le
      ((one_le_inv₀ (pow_pos h.1 _)).mpr (pow_le_one₀ h.1.le h.2)))
  exact hx.imp (hh _) (hh _)

theorem bound_primitive {f : ℂ → ℂ} {N : ℝ} (hf : DifferentiableOn ℂ f A.common)
    (hz : Tendsto f (𝓝[A.common] 0) (𝓝 0)) (hn : ∀ x ∈ A.common, ‖deriv f x‖ ≤ N)
    {x : ℂ} (hx : x ∈ A.common) : ‖f x‖ ≤ N * ‖x‖ := by
  let F := fun t : ℝ => f ((t : ℂ) * x)
  let G := fun t : ℝ => deriv f ((t : ℂ) * x) * x
  have hg (t : ℝ) (ht : t ∈ Ioc 0 1) : HasDerivAt F (G t) t := by
    have hd := hf.differentiableAt (A.isOpen_common.mem_nhds (A.shrink_common hx ht))
    have he : HasDerivAt (fun z : ℂ => z * x) x t := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id (t : ℂ)).mul_const x
    exact (hd.hasDerivAt.comp (t : ℂ) he).comp_ofReal
  have hlim : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    refine hz.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · simpa using ((Complex.continuous_ofReal.tendsto 0).mul_const x).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with t ht
      exact A.shrink_common hx ⟨ht.1, ht.2.le⟩
  have hl := (hlim.const_sub (F 1)).norm
  rw [sub_zero, show F 1 = f x by simp [F]] at hl
  refine le_of_tendsto hl ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with t ht
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := F) (f' := G) (a := t) (b := 1) (C := N * ‖x‖)
    (fun s hs => (hg _ ⟨ht.1.trans_le hs.1, hs.2⟩).hasDerivWithinAt) (fun s hs => by
      rw [show G s = deriv f ((s : ℂ) * x) * x from rfl, norm_mul]
      exact mul_le_mul_of_nonneg_right (hn _ (A.shrink_common hx ⟨ht.1.trans_le hs.1, hs.2.le⟩))
        (norm_nonneg _)) 1 ⟨ht.2.le, le_rfl⟩
  rw [show F 1 = f x by simp [F]] at hh
  exact hh.trans (mul_le_of_le_one_right (mul_nonneg ((norm_nonneg _).trans (hn _ hx)) (norm_nonneg _))
    (sub_le_self _ ht.1.le))

end Dulac.Summability.Domain
