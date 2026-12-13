module

public import Dulac.Recovery.Shrinking

@[expose] public section

/-!
# Connectivity of the common domain

At fixed real part, shrinking the absolute value of the lifted argument
preserves each core inequality. Thus vertical intervals connect all
points to the positive real ray.
-/

noncomputable section

open Set

namespace Dulac.Recovery

lemma Core.vertical (d : Core) {z t : ℂ} (hz : z ∈ d.domain) (hr : t.re = z.re)
    (hi : |t.im| ≤ |z.im|) : t ∈ d.domain := by
  have hn : ‖t‖ ≤ ‖z‖ := by
    have h := mul_self_le_mul_self (abs_nonneg _) hi
    simp only [abs_mul_abs_self] at h
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,hr]
    exact add_le_add_right h _
  have hp := d.Lpos.trans (hr ▸ hz.1)
  have hh := Real.log_le_log (hp.trans_le (Complex.re_le_norm t)) hn
  refine ⟨hr ▸ hz.1,hz.2.trans_le ?_⟩
  rw [gain,gain,hr]
  linarith [mul_le_mul_of_nonneg_left hh d.pos.le]

lemma preconnected_vertical {L : ℝ} {D : Set ℂ}
    (hsub : ∀ z ∈ D, L < z.re) (hreal : ∀ x : ℝ, L < x → (x:ℂ) ∈ D)
    (hvert : ∀ z ∈ D, ∀ t : ℂ, t.re = z.re → |t.im| ≤ |z.im| → t ∈ D) :
    IsPreconnected D := by
  apply isPreconnected_of_forall ((L+1:ℝ):ℂ)
  intro z hz
  let f := fun y : ℝ ↦ (z.re:ℂ) + (y:ℂ)*Complex.I
  let a := Complex.ofReal '' Ioi L
  let b := f '' Icc (-|z.im|) |z.im|
  have ha : (z.re:ℂ) ∈ a := ⟨z.re,hsub z hz,rfl⟩
  have hb : (z.re:ℂ) ∈ b := ⟨0,by simp,by simp [f]⟩
  refine ⟨a ∪ b,?_,Or.inl ⟨L+1,lt_add_one L,rfl⟩,
    Or.inr ⟨z.im,abs_le.mp le_rfl,Complex.re_add_im z⟩,?_⟩
  · rintro _ (⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩)
    · exact hreal x hx
    · exact hvert z hz (f x) (by simp [f]) (by simpa [f] using abs_le.mpr hx)
  · exact IsPreconnected.union _ ha hb (isPreconnected_Ioi.image _ Complex.continuous_ofReal.continuousOn)
      (isPreconnected_Icc.image _ (by unfold f; fun_prop))

theorem Core.preconnected (d : Core) : IsPreconnected d.domain :=
  preconnected_vertical (fun _ h ↦ h.1) (fun _ h ↦ d.real_mem h)
    (fun _ h _ hr hi ↦ d.vertical h hr hi)

theorem Weights.preconnected (w : Weights) : IsPreconnected w.common :=
  preconnected_vertical (fun _ h ↦ h.1.1) (fun _ h ↦ w.real_mem_common h) (fun _ h _ hr hi ↦
    ⟨w.base.vertical h.1 hr hi,fun a ha hn ↦ hi.trans_lt (h.2 a ha hn)⟩)

theorem Weights.preconnected_dom (w : Weights) (n : ℕ) : IsPreconnected (w.dom n) :=
  preconnected_vertical (fun _ h ↦ h.1.1) (fun _ h ↦ w.common_subset n (w.real_mem_common h))
    (fun _ h _ hr hi ↦ ⟨w.base.vertical h.1 hr hi,fun a ha ↦ (h.2 a ha).imp
      (fun hb ↦ hi.trans_lt hb) (fun hb ↦ (w.shrink n a).vertical hb hr hi)⟩)

end Dulac.Recovery
