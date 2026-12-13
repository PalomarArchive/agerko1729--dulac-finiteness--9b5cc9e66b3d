module

public import Dulac.Saddle.DirectionalSeries
public import Dulac.Algebra.Linear

@[expose] public section

/-! # Transfer of directional families to chamber representatives -/

noncomputable section

open Set Filter Topology Dulac.Algebra
open scoped NNReal

namespace Dulac.Summability

def size (k : ℕ) := Real.pi/(8*k)

lemma size_pos {k : ℕ} (hk : 0 < k) : 0 < size k := by unfold size; positivity

lemma size_mul {k : ℕ} (hk : 0 < k) : size k*k = Real.pi/8 := by
  unfold size
  field_simp

def chart (k : ℕ) (hk : 0 < k) : ChamberData 1 where
  grids := integers
  generated := integers_generated
  weights := {Domain.weight k}
  κ := fun _ ↦ 1
  κ_pos := fun _ ↦ zero_lt_one
  ε := size k
  ε_pos := size_pos hk
  angle_le := by
    intro i hi
    rw [Finset.mem_singleton] at hi
    rw [hi,Fin.sum_univ_one,Domain.weight,NNReal.coe_natCast,size_mul hk]
    linarith [Real.pi_pos]

namespace Domain
variable {A : Domain} {d : ℝ}

lemma canRotate_iff : A.CanRotate d ↔ 2*Real.arctan A.a / A.k < d ∧ d < size A.k := by
  have hp : 0 < (A.k:ℝ) := Nat.cast_pos.mpr A.rank
  rw [CanRotate,div_lt_iff₀ hp,←mul_lt_mul_iff_left₀ hp (b := d) (c := size A.k),
    size_mul A.rank,mul_comm d]

lemma canRotate_mono (hd : A.CanRotate d) {e : ℝ} (hde : d ≤ e) (he : e < size A.k) :
    A.CanRotate e := canRotate_iff.mpr ⟨(canRotate_iff.mp hd).1.trans_le hde,he⟩

lemma direction_mem (hd : A.CanRotate d) : (fun _ ↦ d) ∈ box 1 (size A.k) := by
  intro i
  exact ⟨(mul_pos_iff_of_pos_left (Nat.cast_pos.mpr A.rank)).mp (A.angle_pos hd),
    (canRotate_iff.mp hd).2⟩

end Domain

/-- Domain inclusions needed for the transfer. -/
structure Transfer (A : Domain) (d : ℝ) where
  B : Region 1
  aligned : (chart A.k A.rank).Matches B
  wide : Real.pi/2 < B.θ
  summand : ∀ l z, z ∈ B.summand l → physical d (z 0) ∈ A.dom l
  disk : ∀ l : ℕ, A.L * ((l:ℝ)+1) * Real.exp (-(B.deepCore l 0).L)^A.k < 1

lemma Domain.transfer (A : Domain) {d : ℝ} (h : A.CanRotate d) : Nonempty (Transfer A d) := by
  obtain ⟨L,hL,h₁,h₂⟩ := A.winding_domains h
  exact ⟨⟨A.region d h L hL,⟨rfl,fun _ ↦ rfl⟩,A.width_pos h,h₁,h₂⟩⟩

variable {A : Domain} {d r : ℝ} (T : Transfer A d)

def Family.coeff (p : Family A r) (n : ℕ) : ℂ := ∑' l, (p.term l).coeff n

def Family.physical (p : Family A r) (x : Algebra.Point 1) := p.value (x 0)

namespace Transfer

def piece {l : ℕ} (p : Piece (A.dom l)) : Algebra.Piece (T.B.summand l) (T.B.deep l) integers where
  f z := p.f (Summability.physical d (z 0))
  analytic := by
    intro γ t hγ hz
    have hh := p.diff.analyticOnNhd (A.isOpen_dom l) _ (T.summand l _ hz)
    have ha : AnalyticAt ℂ (fun u ↦ Summability.physical d (γ u 0)) t :=
      (analyticAt_const.sub (analyticAt_pi_iff.mp hγ 0)).cexp'
    exact hh.comp_of_eq ha rfl
  bound := p.bound
  norm_le z hz := p.norm_le _ (T.summand l z hz)
  restriction := p.pure (T.B.deep l) d
  onCore z := (p.point_pure d (T.disk l) z).symm

def family (p : Family A r) : Algebra.Family T.B integers r where
  wide := T.wide
  grows := p.grows
  term l := T.piece (p.term l)
  summable := p.summable

lemma cost (p : Family A r) : (T.family p).cost = p.cost := rfl

lemma values (p : Family A r) :
    Region.values (fun _ ↦ d) (T.family p).value =ᶠ[orthant 1] p.physical := by
  filter_upwards [eventually_pos 1] with x hx
  change p.value (Summability.physical d ⟨-Real.log (x 0),d⟩) = p.value (x 0)
  rw [physical_real (hx 0)]

lemma fullPart (p : Family A r) (n l : ℕ) :
    (T.family p).fullPart (fun _ ↦ d) (degree n).val l = (p.term l).coeff n := by
  change ProductSer.full _ _ _ _ ((p.term l).pure (T.B.deep l) d) = _
  rw [Piece.full_pure _ _ (T.disk l)]
  simp [degree_inj]

theorem full (p : Family A r) (n : ℕ) :
    (T.family p).full (fun _ ↦ d) (degree n).val = p.coeff n :=
  tsum_congr fun l ↦ T.fullPart p n l

theorem full_zero (p : Family A r) {α : Exponent 1} (ha : ∀ n, α ≠ (degree n).val) :
    (T.family p).full (fun _ ↦ d) α = 0 := by
  have hi (l : ℕ) : (T.family p).fullPart (fun _ ↦ d) α l = 0 := by
    change ProductSer.full _ _ _ _ ((p.term l).pure (T.B.deep l) d) = _
    rw [Piece.full_pure _ _ (T.disk l)]
    simp [ha]
  simp [Algebra.Family.full,hi]

end Transfer

namespace Family

lemma coeff_summable (p : Family A r) (h : A.CanRotate d) (n : ℕ) :
    Summable (fun l ↦ ‖(p.term l).coeff n‖) := by
  obtain ⟨T⟩ := A.transfer h
  simpa only [T.fullPart] using (T.family p).summable_fullPart (fun _ ↦ d) (degree n).val

/-- A family at every positive direction suffices. Equality of the
germs can come either from the differential equation or from their
Taylor coefficients. -/
theorem chamber {k : ℕ} (hk : 0 < k) {f : Algebra.Point 1 → ℂ}
    (h : ∀ d ∈ Ioo 0 (size k), ∃ (A : Domain) (r : ℝ) (p : Family A r),
      A.k = k ∧ A.CanRotate d ∧ p.physical =ᶠ[orthant 1] f) :
    (chart k hk).Represents f := by
  intro e he
  obtain ⟨A,r,p,rfl,hd,hf⟩ := h (e 0) (he 0)
  obtain ⟨T⟩ := A.transfer hd
  have he' : e = fun _ ↦ e 0 := funext fun i ↦ congrArg e (Subsingleton.elim _ _)
  refine ⟨T.B,r,T.family p,T.aligned,?_⟩
  exact (congrArg (fun b ↦ Region.values b (T.family p).value) he').eventuallyEq.trans
    ((T.values p).trans hf)

theorem expansion (p : Family A r) (hd : A.CanRotate d) (h : InChamber p.physical) (n : ℕ) :
    h.expansion (degree n).val = p.coeff n := by
  obtain ⟨T⟩ := A.transfer hd
  rw [h.expansion_eq (T.family p) (T.aligned.admissible (A.direction_mem hd) T.wide) (T.values p)]
  exact T.full p n

/-- Data from any two available directions of the same rank determine
the same positive germ precisely when their Taylor coefficients agree. -/
theorem same_iff {B : Domain} {s e : ℝ} (p : Family A r) (q : Family B s)
    (hk : B.k = A.k) (ha : A.CanRotate d) (hb : B.CanRotate e) :
    p.physical =ᶠ[orthant 1] q.physical ↔ p.coeff = q.coeff := by
  let t := max d e
  have ht : t < size A.k := max_lt (Domain.canRotate_iff.mp ha).2
    ((Domain.canRotate_iff.mp hb).2.trans_eq (congrArg size hk))
  have h₁ := Domain.canRotate_mono ha (le_max_left d e) ht
  have h₂ := Domain.canRotate_mono hb (le_max_right d e) (ht.trans_eq (congrArg size hk.symm))
  obtain ⟨T⟩ := A.transfer h₁
  obtain ⟨S⟩ := B.transfer h₂
  let u : Algebra.Point 1 := fun _ ↦ t
  have hT : T.B.admissible u := T.aligned.admissible (A.direction_mem h₁) T.wide
  have hS : S.B.admissible u := S.aligned.admissible (B.direction_mem h₂) S.wide
  constructor
  · intro h
    have hv := (T.family p).full_unique (S.family q) hT hS
      ((T.values p).trans (h.trans (S.values q).symm))
    funext n
    exact (T.full p n).symm.trans ((congrFun hv _).trans (S.full q n))
  intro h
  have hw : Real.pi/2 < (T.B.join S.B).θ := lt_min T.wide S.wide
  have hr : 1 < min r s := lt_min p.grows q.grows
  have hG : GridSubset integers integers := fun _ ↦ Subset.rfl
  let P := (T.family p).restrict (T.B.join_left S.B) hw hG hr (min_le_left _ _)
  let Q := (S.family q).restrict (T.B.join_right S.B) hw hG hr (min_le_right _ _)
  have hi : T.B.weights = S.B.weights := by
    rw [T.aligned.1,S.aligned.1]
    change {Domain.weight A.k} = ({Domain.weight B.k}:Finset (Exponent 1))
    rw [hk]
  have hu : (T.B.join S.B).admissible u := by
    intro i hi'
    change i ∈ T.B.weights ∪ S.B.weights at hi'
    rw [hi,Finset.union_self] at hi'
    exact lt_min (hT _ (hi.symm ▸ hi')) (hS _ hi')
  have hP : P.full u = (T.family p).full u := P.full_unique _ hu hT (EventuallyEq.rfl)
  have hQ : Q.full u = (S.family q).full u := Q.full_unique _ hu hS (EventuallyEq.rfl)
  have he : P.full u = Q.full u := by
    rw [hP,hQ]
    funext α
    by_cases hm : ∃ n, α = (degree n).val
    · obtain ⟨n,rfl⟩ := hm
      exact (T.full p n).trans ((congrFun h n).trans (S.full q n).symm)
    · push Not at hm
      exact (T.full_zero p hm).trans (S.full_zero q hm).symm
  have hv := (P.eqOn_iff Q hu).mpr he
  filter_upwards [(T.B.join S.B).eventually_common hu,T.values p,S.values q] with x hx hy hz
  exact hy.symm.trans ((hv hx).trans hz)

/-- Uniformly matching Taylor data in all directions give an actual
chamber germ. -/
theorem inChamber_of_coeff (p : Family A r) (hA : A.CanRotate d)
    (h : ∀ e ∈ Ioo 0 (size A.k), ∃ (B : Domain) (s : ℝ) (q : Family B s),
      B.k = A.k ∧ B.CanRotate e ∧ q.coeff = p.coeff) : InChamber p.physical := by
  refine ⟨chart A.k A.rank,chamber A.rank fun e he ↦ ?_⟩
  obtain ⟨B,s,q,hk,hB,hc⟩ := h e he
  exact ⟨B,s,q,hk,hB,(q.same_iff p hk.symm hB hA).mpr hc⟩

end Family
end Dulac.Summability
