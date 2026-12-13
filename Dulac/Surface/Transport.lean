module

public import Dulac.Surface.Exceptional

@[expose] public section

/-! # Compatibility of the ambient and polynomial strict transforms -/

namespace Dulac.Surface

open Set Function Filter Resolution
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Energy.speed (S : Energy E) (p : E) (k : ℕ) (x : E) := (S.len (x-p))⁻¹^k

theorem Energy.speed_pos (S : Energy E) {p x : E} (k : ℕ) (h : x ≠ p) :
    0 < S.speed p k x := pow_pos (inv_pos.mpr (S.len_pos (sub_ne_zero.mpr h))) _

theorem Energy.speed_an (S : Energy E) {p x : E} (k : ℕ) (h : x ≠ p) :
    AnalyticAt ℝ (S.speed p k) x := by
  have hl : AnalyticAt ℝ (fun y => S.len (y-p)) x :=
    (S.len_an (sub_ne_zero.mpr h)).comp_of_eq (analyticAt_id.sub analyticAt_const) rfl
  exact (hl.inv (S.len_pos (sub_ne_zero.mpr h)).ne').pow k

/-- The field on the graph outside the exceptional fibre. -/
def Energy.transport (S : Energy E) (p : E) (k : ℕ) (X : E → E) (y : E × E) :=
  fderiv ℝ (S.up p) y.1 (S.speed p k y.1 • X y.1)

theorem down_velocity {P Q r s : Poly} {a : ℝ} {k : ℕ} (h : Transform P Q a k r s) (u : Plane) :
    fderiv ℝ (down a) u (u.1^k • field r s u) = field P Q (down a u) := by
  let w := u.1^k • field r s u
  let γ := fun t : ℝ => u + t • w
  have h0 : γ 0 = u := by simp [γ]
  have hd : HasDerivAt γ w 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add u
  have ht := h.down_deriv (γ := γ) (t := 0) (by rw [h0]; exact hd)
  have hl := (down_an a (γ 0)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hd
  simpa only [h0] using hl.unique ht

namespace Tilt

variable [CompleteSpace E] {D : Set E} {p : E} {B : Patch D p}
  {G : Frame B} {S : Energy E} {v : E} {a : ℝ} (H : Tilt G S v a)
  {r s : Poly} {k : ℕ} {X : E → E}

theorem velocity (h : Transform B.P B.Q a k r s) :
    ∀ᶠ u in 𝓝 (0 : Plane), 0 < H.e * u.1 →
      fderiv ℝ (down a) u ((H.patch k r s).model u) =
        S.speed p k (B.lift (down a u)) • B.model (down a u) := by
  filter_upwards [H.agrees] with u hu hs
  have he : (H.patch k r s).model u =
      (S.speed p k (B.lift (down a u)) * B.rate (down a u)) • (u.1^k • field r s u) := by
    change (B.rate (down a u) * H.factor u ^ k) • field r s u = _
    rw [(hu hs).2.2, smul_smul, Energy.speed, div_eq_mul_inv, mul_pow]
    congr 1
    ring
  rw [he, map_smul, down_velocity h, Patch.model, smul_smul]

theorem transport (h : Transform B.P B.Q a k r s) (hm : B.Models X) :
    (H.patch k r s).OnPhysical (S.transport p k X) := by
  have hf : ∀ᶠ u in 𝓝 (0 : Plane), H.lift u ∈ S.lifted D p →
      S.transport p k X (H.lift u) = fderiv ℝ H.lift u ((H.patch k r s).model u) := by
    filter_upwards [H.physical, eventually_eventually_nhds.mpr H.agrees, H.velocity h,
      (down_lim a).eventually (B.al.eventually_analyticAt.and B.cl),
      (B.lt.comp (down_lim a)).eventually hm] with u hu ha hv hb he hx
    obtain ⟨hs,hd⟩ := hu.mp hx
    have hn := (ha.self_of_nhds hs).1
    have hp : Continuous (fun z : Plane => H.e * z.1) := continuous_const.mul continuous_fst
    have hl : H.lift =ᶠ[𝓝 u] S.up p ∘ B.lift ∘ down a := by
      filter_upwards [ha, hp.continuousAt (Ioi_mem_nhds hs)] with y hy hy'
      exact (hy hy').2.1
    have hder := ((S.up_an hn).differentiableAt.hasFDerivAt.comp u
      (hb.1.differentiableAt.hasFDerivAt.comp u (down_an a u).differentiableAt.hasFDerivAt))
    rw [hl.fderiv_eq, hder.fderiv]
    have he' : X (B.lift (down a u)) = fderiv ℝ B.lift (down a u) (B.model (down a u)) := by
      simpa [Patch.vector,hb.2] using he (subset_closure hd)
    simp only [ContinuousLinearMap.comp_apply, hv hs, map_smul, Energy.transport, lift, he']
  have hc : Tendsto H.coord (𝓝 (p,v)) (𝓝 0) := by simpa [H.c0] using H.ac.continuousAt.tendsto
  filter_upwards [hc.eventually hf, H.lc] with y hy he hm'
  rw [he (subset_closure hm')] at hy
  exact hy hm'

end Tilt
end
end Dulac.Surface
