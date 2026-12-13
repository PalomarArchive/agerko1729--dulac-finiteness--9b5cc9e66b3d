module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

/-!
# Directional sums in a ramified coordinate

In the inverse-power coordinate the fixed domain is the union
of two translated half-planes. Each term extends across the
origin to a shrinking full disc. The index cost is exponential.
-/

noncomputable section

open Filter Topology

namespace Dulac.Summability

structure Domain where
  k : ℕ
  rank : 0 < k
  a : ℝ
  pos : 0 < a
  small : a < 1
  L : ℝ
  large : 2 ≤ L

namespace Domain

variable (A : Domain)

def proj (b : ℝ) (w : ℂ) := w.re - b * w.im

def coord (x : ℂ) := (x ^ A.k)⁻¹

def common : Set ℂ := {x | A.L < proj A.a (A.coord x) ∨ A.L < proj 1 (A.coord x)}

def disk (l : ℕ) : Set ℂ := {x | A.L * ((l : ℝ) + 1) * ‖x‖ ^ A.k < 1}

def dom (l : ℕ) := A.common ∪ A.disk l

theorem Lpos : 0 < A.L := lt_of_lt_of_le (by norm_num) A.large

@[simp] theorem zero_mem_disk (l : ℕ) : 0 ∈ A.disk l := by simp [disk, A.rank.ne']

theorem not_zero {x : ℂ} (h : x ∈ A.common) : x ≠ 0 := by
  rintro rfl
  simp [common, coord, A.rank.ne', proj, A.Lpos.not_gt] at h

theorem isOpen_common : IsOpen A.common := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have hn := pow_ne_zero A.k (A.not_zero hx)
  have hc (b : ℝ) : ContinuousAt (fun z => proj b (A.coord z)) x := by
    have h : ContinuousAt A.coord x := (continuousAt_id.pow A.k).inv₀ hn
    exact (Complex.continuous_re.continuousAt.comp h).sub
      (continuousAt_const.mul (Complex.continuous_im.continuousAt.comp h))
  rcases hx with hx | hx
  · exact ((hc _).eventually (lt_mem_nhds hx)).mono fun _ hz => Or.inl hz
  · exact ((hc _).eventually (lt_mem_nhds hx)).mono fun _ hz => Or.inr hz

theorem isOpen_disk (l : ℕ) : IsOpen (A.disk l) := isOpen_lt (by fun_prop) continuous_const

theorem isOpen_dom (l : ℕ) : IsOpen (A.dom l) := A.isOpen_common.union (A.isOpen_disk l)

theorem disk_antitone : Antitone A.disk := by
  intro i j hij x hx
  change A.L * ((i : ℝ) + 1) * ‖x‖ ^ A.k < 1
  refine lt_of_le_of_lt ?_ hx
  gcongr
  exact A.Lpos.le

theorem antitone : Antitone A.dom :=
  fun _ _ h _ hx => hx.imp_right fun he => A.disk_antitone h he

theorem proj_le {b : ℝ} (hb : 0 ≤ b) (h : b ≤ 1) (w : ℂ) : proj b w ≤ 2 * ‖w‖ := by
  have hn : -w.im ≤ ‖w‖ := by simpa using Complex.im_le_norm (-w)
  have hi := (mul_le_mul_of_nonneg_left hn hb).trans
    (mul_le_of_le_one_left (norm_nonneg _) h)
  rw [proj, two_mul, sub_eq_add_neg, ← mul_neg]
  exact add_le_add (Complex.re_le_norm _) hi

theorem norm_bound {l : ℕ} {x : ℂ} (hx : x ∈ A.dom l) : A.L * ‖x‖ ^ A.k < 2 := by
  rcases hx with hx | hx
  · have hn : 0 < ‖x‖ ^ A.k := pow_pos (norm_pos_iff.mpr (A.not_zero hx)) _
    have he : A.L < 2 * ‖A.coord x‖ := hx.elim
      (fun h => h.trans_le (proj_le A.pos.le A.small.le _))
      (fun h => h.trans_le (proj_le zero_le_one le_rfl _))
    rwa [coord, norm_inv, norm_pow, ← div_eq_mul_inv, lt_div_iff₀ hn] at he
  · have h := A.disk_antitone (Nat.zero_le _) hx
    simp only [disk, Set.mem_ofPred_eq, Nat.cast_zero, zero_add, mul_one] at h
    exact h.trans (by norm_num)

end Domain

structure Piece (U : Set ℂ) where
  f : ℂ → ℂ
  diff : DifferentiableOn ℂ f U
  bound : ℝ
  norm_le : ∀ x ∈ U, ‖f x‖ ≤ bound

structure Family (A : Domain) (r : ℝ) where
  grows : 1 < r
  term : (l : ℕ) → Piece (A.dom l)
  summable : Summable (fun l => r ^ l * (term l).bound)

namespace Family

variable {A : Domain} {r : ℝ} (p : Family A r)

def cost := ∑' l, r ^ l * (p.term l).bound

def value (x : ℂ) := ∑' l, (p.term l).f x

theorem bound_nonneg (l : ℕ) : 0 ≤ (p.term l).bound :=
  (norm_nonneg _).trans ((p.term l).norm_le 0 (Or.inr (A.zero_mem_disk l)))

theorem bound_le (l : ℕ) : (p.term l).bound ≤ r ^ l * (p.term l).bound :=
  le_mul_of_one_le_left (p.bound_nonneg _) (one_le_pow₀ p.grows.le)

theorem cost_nonneg : 0 ≤ p.cost :=
  tsum_nonneg fun l => (p.bound_nonneg l).trans (p.bound_le l)

theorem summable_bound : Summable (fun l => (p.term l).bound) :=
  Summable.of_nonneg_of_le p.bound_nonneg p.bound_le p.summable

theorem summable_norm {x : ℂ} (hx : x ∈ A.common) : Summable (fun l => ‖(p.term l).f x‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => (p.term l).norm_le x (Or.inl hx))
    p.summable_bound

theorem norm_value {x : ℂ} (hx : x ∈ A.common) : ‖p.value x‖ ≤ p.cost :=
  (norm_tsum_le_tsum_norm (p.summable_norm hx)).trans
    ((p.summable_norm hx).tsum_le_tsum (fun l =>
      ((p.term l).norm_le x (Or.inl hx)).trans (p.bound_le l)) p.summable)

theorem diff : DifferentiableOn ℂ p.value A.common :=
  Complex.differentiableOn_tsum_of_summable_norm p.summable_bound
    (fun l => (p.term l).diff.mono Set.subset_union_left) A.isOpen_common
    (fun l x hx => (p.term l).norm_le x (Or.inl hx))

theorem trace : Tendsto p.value (𝓝[A.common] 0) (𝓝 (p.value 0)) := by
  refine tendsto_tsum_of_dominated_convergence p.summable_bound (fun l => ?_) ?_
  · exact ((p.term l).diff.differentiableAt ((A.isOpen_dom _).mem_nhds
      (Or.inr (A.zero_mem_disk _)))).continuousAt.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin] with x hx l
  exact (p.term l).norm_le x (Or.inl hx)

end Family
end Dulac.Summability
