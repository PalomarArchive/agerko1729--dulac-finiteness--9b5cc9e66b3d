module

public import Dulac.Recovery.Division

@[expose] public section

/-!
# Exact division at a prescribed exponent

If all coefficients below `r` vanish, separate the equality term from the
strict tail. The target grid is only required to contain zero and the
translated high powers.
-/

noncomputable section

namespace Dulac.Recovery

lemma Grid.exists_gap (G : Grid) (r : ℝ) :
    ∃ b, r < b ∧ ∀ a ∈ G.points, r < a → b ≤ a := by
  classical
  let s := (G.low (r+1)).filter (r < ·)
  let b := (insert (r+1) s).min' (Finset.insert_nonempty ..)
  refine ⟨b, ?_, ?_⟩
  · have hb : b ∈ insert (r+1) s := Finset.min'_mem _ _
    rcases Finset.mem_insert.mp hb with he | hs
    · rw [he]; exact lt_add_one _
    · exact (Finset.mem_filter.mp hs).2
  · intro a ha hr
    rcases lt_or_ge a (r+1) with hab | hab
    · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Grid.mem_low.mpr ⟨ha,hab⟩,hr⟩))
    · exact (Finset.min'_le _ _ (Finset.mem_insert_self ..)).trans hab

theorem Gap.exists_core (d : Core) {b r : ℝ} (hr : 0 ≤ r) (hb : r < b) :
    ∃ e, Gap d e b r := by
  let k := d.κ * b / (b-r)
  have hk : 0 < k := div_pos (mul_pos d.pos (hr.trans_lt hb)) (sub_pos.mpr hb)
  let e := Core.mk (d.L+k) k hk (lt_add_of_pos_left _ d.Lpos)
  exact ⟨e,hr,hb,le_add_of_nonneg_right hk.le, (div_mul_cancel₀ _ (sub_ne_zero.mpr hb.ne')).ge⟩

namespace Ser

variable {G H : Grid} {d e : Core} {b r a : ℝ}
  (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A single term in the polynomial space. -/
def single (ha : a ∈ G.points) : E →ₗ[ℂ] Poly G E :=
  (Finsupp.lsingle a).codRestrict _ fun v ↦ by
    intro x hx
    have he : x = a := Finset.mem_singleton.mp (Finsupp.support_single_subset hx)
    exact he ▸ ha

/-- The term `s ^ a` times the input vector. -/
def term (d : Core) (ha : a ∈ G.points) : E →L[ℂ] Ser G d E :=
  ((fromPoly G d E).comp (single E ha)).mkContinuous (Real.exp (-a*d.L)) (by
    intro v
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro T
    change ‖eval T.val (Finsupp.single a v)‖ ≤ _
    rw [eval_single]
    exact d.norm_term (G.nonneg _ ha) v T.property)

variable {E}

@[simp] theorem point_term (ha : a ∈ G.points) (T : d.domain) (v : E) :
    point G d E T (term E d ha v) = power a T.val • v := by
  exact eval_single T.val a v

variable [CompleteSpace E]

@[simp] theorem coeff_term (ha : a ∈ G.points) (x : ℝ) (v : E) :
    coeff G d E x (term E d ha v) = if x = a then v else 0 := by
  change coeff G d E x (fromPoly G d E (single E ha v)) = _
  rw [coeff_fromPoly]
  change Finsupp.single a v x = _
  simp [Finsupp.single_apply, eq_comm]

lemma eval_cut_eq_term {f : Ser G d E} (hr : r < b)
    (hzero : ∀ a < b, a ≠ r → coeff G d E a f = 0) (T : ℂ) :
    eval T (cut G d E b f).val = power r T • coeff G d E r f := by
  rw [eval_cut]
  refine Finset.sum_eq_single r ?_ ?_
  · intro a ha har
    rw [hzero a (Grid.mem_low.mp ha).2 har, smul_zero]
  · intro hr'
    have h : r ∉ G.points := fun hm ↦ hr' (Grid.mem_low.mpr ⟨hm,hr⟩)
    rw [coeff_outside h, smul_zero]

variable (E) (h0 : 0 ∈ H.points) (hg : ∀ a ∈ G.points, b ≤ a → a - r ∈ H.points)
  (h : Gap d e b r)

/-- Exact division on the subspace where all terms below `r` vanish and
no power strictly between `r` and `b` occurs. -/
def divide : Ser G d E →L[ℂ] Ser H e E :=
  (term E e h0).comp (coeff G d E r) + divideTail E hg h

variable {E}

theorem point_divide {f : Ser G d E} (hz : ∀ a < b, a ≠ r → coeff G d E a f = 0)
    (T : e.domain) :
    point H e E T (divide E h0 hg h f) =
      power (-r) T.val • point G d E ⟨T.val,h.nested T.property⟩ f := by
  simp only [divide, add_apply, ContinuousLinearMap.comp_apply, map_add, point_term, power_zero,
    one_smul, point_divideTail, tail_apply, map_sub, point_fromPoly, eval_cut_eq_term h.lt hz,
    smul_sub, smul_smul, ← power_add, neg_add_cancel]
  abel

theorem coeff_divide {f : Ser G d E} (hz : ∀ a < b, a ≠ r → coeff G d E a f = 0)
    (x : ℝ) :
    coeff H e E x (divide E h0 hg h f) = coeff G d E (x+r) f := by
  simp only [divide, add_apply, ContinuousLinearMap.comp_apply, map_add, coeff_term,
    coeff_divideTail, coeff_tail]
  by_cases he : x = 0
  · simp [he, h.lt]
  · by_cases hx : x+r < b
    · simp [he, hx, hz (x+r) hx (by simpa using he)]
    · simp [he, hx]

/-- The exact-division assertion of Lemma 3.6. A single smaller core and a
single bounded linear map work for all functions with the indicated vanishing. -/
theorem exists_divide (d : Core) (hr : 0 ≤ r) (h0 : 0 ∈ H.points)
    (hg : ∀ a ∈ G.points, r < a → a - r ∈ H.points) :
    ∃ (e : Core) (he : e.domain ⊆ d.domain) (D : Ser G d E →L[ℂ] Ser H e E),
      ∀ f, (∀ a < r, coeff G d E a f = 0) →
        (∀ T : e.domain, point H e E T (D f) =
          power (-r) T.val • point G d E ⟨T.val,he T.property⟩ f) ∧
        (∀ x, coeff H e E x (D f) = coeff G d E (x+r) f) := by
  obtain ⟨b,hb,hgap⟩ := G.exists_gap r
  obtain ⟨e,h⟩ := Gap.exists_core d hr hb
  have hg' : ∀ a ∈ G.points, b ≤ a → a - r ∈ H.points :=
    fun a ha hx ↦ hg a ha (hb.trans_le hx)
  refine ⟨e,h.nested,divide E h0 hg' h,fun f hf ↦ ?_⟩
  have hz : ∀ a < b, a ≠ r → coeff G d E a f = 0 := by
    intro a ha har
    rcases har.lt_or_gt with hx | hx
    · exact hf a hx
    · exact coeff_outside (fun hm ↦ ha.not_ge (hgap a hm hx)) f
  exact ⟨point_divide h0 hg' h hz,coeff_divide h0 hg' h hz⟩

end Ser
end Dulac.Recovery
