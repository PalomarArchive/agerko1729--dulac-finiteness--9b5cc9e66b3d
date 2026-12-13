module

public import Dulac.Recovery.Maximum

@[expose] public section

/-!
# Interpolation on a holomorphic slab

Use a real level coordinate `Re H` for a holomorphic change of variable
`H`. The change of variable need not be injective. A norm bound on
the two end faces interpolates arithmetically at the middle level.
The lateral boundary and the ends at infinity may carry a bound of one.
-/

noncomputable section

open Set Metric

namespace Dulac.Recovery

structure Slab where
  dom : Set ℂ
  hOpen : IsOpen dom
  H : ℂ → ℂ
  diff : ∀ z ∈ closure dom, DifferentiableAt ℂ H z

namespace Slab

variable (S : Slab) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def level (z : ℂ) : ℝ := (S.H z).re

def band (t : ℝ) : Set ℂ :=
  closure S.dom ∩ S.level ⁻¹' Icc (t-1) (t+1)

lemma level_cont : ContinuousOn S.level (closure S.dom) := fun z hz ↦
  (Complex.continuous_re.continuousAt.comp (S.diff z hz).continuousAt).continuousWithinAt

lemma isClosed_band (t : ℝ) : IsClosed (S.band t) :=
  S.level_cont.preimage_isClosed_of_isClosed isClosed_closure isClosed_Icc

/-- The three-lines bound in arithmetic-mean form. -/
theorem interpolate {t A B : ℝ} (ha : 1 ≤ A) (hb : 1 ≤ B) {f : ℂ → E}
    (hf : ∀ z ∈ S.band t, DifferentiableAt ℂ f z)
    (hA : ∀ z ∈ S.dom, S.level z = t-1 → ‖f z‖ ≤ A)
    (hB : ∀ z ∈ S.dom, S.level z = t+1 → ‖f z‖ ≤ B)
    (hs : ∀ z ∈ S.band t, z ∉ S.dom → ‖f z‖ ≤ 1)
    (hinf : ∃ R, ∀ z ∈ S.band t, R ≤ ‖z‖ → ‖f z‖ ≤ 1)
    {T : ℂ} (hT : T ∈ S.dom) (hl : S.level T = t) :
    ‖f T‖ ≤ (A+B)/2 := by
  obtain ⟨R,hR⟩ := hinf
  let C := (A+B)/2
  let m := (B-A)/(A+B)
  have hc : 0 < C := by dsimp [C]; linarith
  have he : C*m = (B-A)/2 := by
    have : A+B ≠ 0 := by linarith
    dsimp [C,m]
    field_simp
  let U := (S.dom ∩ S.level ⁻¹' Ioo (t-1) (t+1)) ∩ ball 0 (max R (‖T‖+1))
  have ho : IsOpen U :=
    ((S.level_cont.mono subset_closure).isOpen_inter_preimage S.hOpen isOpen_Ioo).inter isOpen_ball
  have hcl : closure U ⊆ S.band t :=
    closure_minimal (fun z hz ↦ ⟨subset_closure hz.1.1,hz.1.2.1.le,hz.1.2.2.le⟩) (S.isClosed_band t)
  let g := fun z ↦ Complex.exp ((-(m:ℂ))*(S.H z - (t:ℂ))) • f z
  have hg (z : ℂ) : ‖g z‖ = Real.exp (-(m*(S.level z-t))) * ‖f z‖ := by
    simp [g,norm_smul,Complex.norm_exp,Complex.mul_re,level]
  have hd (z : ℂ) (hz : z ∈ closure U) : DifferentiableAt ℂ g z := by
    have hh := S.diff z (hcl hz).1
    have hff := hf z (hcl hz)
    unfold g
    fun_prop
  have hdc : DiffContOnCl ℂ g U :=
    ⟨fun z hz ↦ (hd z (subset_closure hz)).differentiableWithinAt,
      fun z hz ↦ (hd z hz).continuousAt.continuousWithinAt⟩
  have hx (z : ℂ) (hz : z ∈ frontier U) : ‖g z‖ ≤ C := by
    have hj := hcl (frontier_subset_closure hz)
    have hout : z ∉ U := by rw [← ho.interior_eq]; exact hz.2
    have hleft : t-1 ≤ S.level z := hj.2.1
    have hright : S.level z ≤ t+1 := hj.2.2
    let X := S.level z - t
    have hlow : 1 ≤ C*(m*X+1) := by
      rw [mul_add,← mul_assoc,he,mul_one]
      dsimp [C,X]
      rcases le_total A B with h | h
      · linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hleft)]
      · linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hright)]
    have hnorm : ‖f z‖ ≤ C*(m*X+1) := by
      by_cases hz' : z ∈ S.dom
      · rcases hleft.eq_or_lt with h | h
        · rw [show X = -1 by dsimp [X]; linarith,mul_add,← mul_assoc,he]
          dsimp [C]
          linarith [hA z hz' h.symm]
        rcases hright.eq_or_lt with h' | h'
        · rw [show X = 1 by dsimp [X]; linarith,mul_add,← mul_assoc,he]
          dsimp [C]
          linarith [hB z hz' h']
        have hfar : R ≤ ‖z‖ := by
          by_contra! hn
          exact hout ⟨⟨hz',h,h'⟩,mem_ball_zero_iff.mpr (hn.trans_le (le_max_left _ _))⟩
        exact (hR z hj hfar).trans hlow
      · exact (hs z hj hz').trans hlow
    rw [hg,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_comm]
    exact hnorm.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hc.le)
  have ht : T ∈ U := ⟨⟨hT,by simp [hl]⟩,
    mem_ball_zero_iff.mpr ((lt_add_one _).trans_le (le_max_right _ _))⟩
  have hj := Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball.subset (show U ⊆ _ from inter_subset_right)) hdc hx (subset_closure ht)
  simpa only [hg,hl,sub_self,mul_zero,neg_zero,Real.exp_zero,one_mul] using hj

/-- Patch the middle-level estimates despite exponentially small jumps
between neighbouring functions. The concavity of `2 - 2⁻ⁿ` absorbs the
jumps. -/
theorem propagate (X : ℝ) (f : ℕ → ℂ → E)
    (hf : ∀ (n : ℕ) z, z ∈ S.band (X+n) → DifferentiableAt ℂ (f n) z)
    (hs : ∀ (n : ℕ) z, z ∈ S.band (X+n) → z ∉ S.dom → ‖f n z‖ ≤ 1)
    (hi : ∀ n : ℕ, ∃ R, ∀ z ∈ S.band (X+n), R ≤ ‖z‖ → ‖f n z‖ ≤ 1)
    (hbd : ∀ n : ℕ, ∃ A, ∀ z ∈ S.dom, S.level z = X+n → ‖f n z‖ ≤ A)
    (hzero : ∀ z ∈ S.dom, S.level z = X → ‖f 0 z‖ ≤ 1)
    (hlast : ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ S.dom, S.level z = X+n → ‖f n z‖ ≤ 1)
    (hj : ∀ (n : ℕ) z, z ∈ S.dom → S.level z ∈ Icc (X+n) (X+n+1) →
      ‖f (n+1) z - f n z‖ ≤ (1/2:ℝ)^n / 8)
    (n : ℕ) (z : ℂ) (hz : z ∈ S.dom) (he : S.level z = X+n) : ‖f n z‖ ≤ 2 := by
  classical
  let A := fun n : ℕ ↦ insert 1 {y : ℝ | ∃ z ∈ S.dom, S.level z = X+n ∧ ‖f n z‖ = y}
  let M := fun n : ℕ ↦ sSup (A n)
  have hab (m : ℕ) : BddAbove (A m) := by
    obtain ⟨C,hC⟩ := hbd m
    refine ⟨max 1 C, ?_⟩
    rintro _ (rfl | ⟨v,hv,hv',rfl⟩)
    · exact le_max_left _ _
    · exact (hC v hv hv').trans (le_max_right _ _)
  have hone (m : ℕ) : 1 ≤ M m := le_csSup (hab m) (mem_insert _ _)
  have hu (m : ℕ) (v : ℂ) (hv : v ∈ S.dom) (hv' : S.level v = X+m) :
      ‖f m v‖ ≤ M m := le_csSup (hab m) (Or.inr ⟨v,hv,hv',rfl⟩)
  have hu' (m : ℕ) (c : ℝ) (hc : 1 ≤ c)
      (hu : ∀ v ∈ S.dom, S.level v = X+m → ‖f m v‖ ≤ c) : M m ≤ c := by
    refine csSup_le (show (A m).Nonempty from ⟨1,mem_insert _ _⟩) ?_
    rintro _ (rfl | ⟨v,hv,hv',rfl⟩)
    · exact hc
    · exact hu v hv hv'
  let g := fun m : ℕ ↦ M m + (1/2:ℝ)^m
  have hh (m : ℕ) : g (m+1) ≤ (g m + g (m+2))/2 := by
    let u := (1/2:ℝ)^m / 8
    have hp : 0 ≤ u := by positivity
    have ha : 1 ≤ M m + u := (hone m).trans (le_add_of_nonneg_right hp)
    have hb : 1 ≤ M (m+2) + u := (hone _).trans (le_add_of_nonneg_right hp)
    have hmid : M (m+1) ≤ ((M m+u) + (M (m+2)+u))/2 := by
      refine hu' _ _ (by linarith) fun v hv hv' ↦ S.interpolate ha hb (hf _) ?_ ?_ (hs _) (hi _) hv hv'
      · intro y hy hy'
        have hxy : S.level y = X+m := by push_cast at hy'; linarith
        have h := hj m y hy ⟨hxy.ge,by linarith⟩
        exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add (hu m y hy hxy) h)
      · intro y hy hy'
        have hxy : S.level y = X+(m+2:ℕ) := by push_cast at hy' ⊢; linarith
        have h := hj (m+1) y hy ⟨by linarith,hy'.le⟩
        rw [pow_succ] at h
        have hdiff : ‖f (m+1) y - f (m+2) y‖ ≤ u := by
          rw [norm_sub_rev]
          change ‖f (m+2) y - f (m+1) y‖ ≤ _ at h
          dsimp only [u] at hp ⊢
          linarith
        exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add (hu (m+2) y hy hxy) hdiff)
    dsimp only [g]
    rw [pow_succ,show (m+2:ℕ) = (m+1)+1 from rfl,pow_succ,pow_succ]
    dsimp only [u] at hmid
    linarith
  obtain ⟨N,hN⟩ := hlast
  have hN' (m : ℕ) (hm : N ≤ m) : g m ≤ 2 := by
    dsimp [g]
    have h := hu' m 1 le_rfl (hN m hm)
    linarith [show (1/2:ℝ)^m ≤ 1 from pow_le_one₀ (by norm_num) (by norm_num)]
  have hgood (m : ℕ) : g m ≤ 2 := by
    induction m with
    | zero =>
      have h := hu' 0 1 le_rfl (by simpa using hzero)
      dsimp [g]
      linarith
    | succ m ih =>
      by_contra! h
      have hinc (k : ℕ) : 2 < g (m+k+1) ∧ g (m+k) < g (m+k+1) := by
        induction k with
        | zero => exact ⟨h,ih.trans_lt h⟩
        | succ k ih =>
          have hj := hh (m+k)
          change 2 < g (m+k+2) ∧ g (m+k+1) < g (m+k+2)
          constructor <;> linarith
      exact (hinc N).1.not_ge (hN' _ (by omega))
  exact (hu n z hz he).trans ((le_add_of_nonneg_right (by positivity)).trans (hgood n))

end Slab
end Dulac.Recovery
