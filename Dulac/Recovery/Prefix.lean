module

public import Dulac.Recovery.Presentation
public import Dulac.Recovery.Growth

@[expose] public section

/-!
# Exponential truncation of weighted presentations

Partial sums of a presentation agree up to an error exponentially small
in the smaller truncation index. The estimates apply whenever the
summands involved are defined, including outside the common domain.
-/

noncomputable section

open Filter Topology

namespace Dulac.Recovery

/-- Truncation index at a real level. -/
def idx (q x : ℝ) : ℕ := ⌈Real.exp (q*x)⌉₊

lemma idx_mono {q x s y : ℝ} (h : q*x ≤ s*y) : idx q x ≤ idx s y :=
  Nat.ceil_mono (Real.exp_le_exp.mpr h)

lemma idx_log {x s : ℝ} (hs : 0 ≤ s*x) {n : ℕ} (hn : n < idx s x) :
    Real.log (n+1) ≤ Real.log 2 + s*x := by
  have h : (n:ℝ) < Real.exp (s*x) := Nat.lt_ceil.mp hn
  have he := Real.one_le_exp_iff.mpr hs
  have h' : (n:ℝ)+1 ≤ 2*Real.exp (s*x) := by linarith
  simpa only [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (Real.exp_ne_zero _), Real.log_exp]
    using Real.log_le_log (show 0 < (n:ℝ)+1 by positivity) h'

/-- Truncating at an exponential index gives superexponential accuracy. -/
lemma idx_error {s q R : ℝ} (hr : 1 < R) (hq : 0 < q) (hs : q < s) (A : ℝ) :
    ∀ᶠ x : ℝ in atTop, A / R ^ idx s x < small q x := by
  have hR := Real.log_pos hr
  filter_upwards [dominates_exp hs (2 / Real.log R), exp_grows hq A] with x hx ha
  have h : 2 * Real.exp (q*x) ≤ idx s x * Real.log R := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hR] at hx
    exact hx.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) hR.le)
  rw [div_lt_iff₀ (pow_pos (zero_lt_one.trans hr) _), small,
    ← Real.exp_log (zero_lt_one.trans hr), ← Real.exp_nat_mul, ← Real.exp_add]
  linarith [Real.add_one_le_exp (-Real.exp (q*x) + idx s x * Real.log R)]

namespace Presentation

universe u
variable {G : Grid} {w : Weights} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (p : Presentation G w E)

/-- Partial sum on the domain of its last summand. -/
def initial (n : ℕ) (z : ℂ) : E := ∑ j ∈ Finset.range n, p.f j z

/-- The exponentially truncated family on a moving slab. -/
def approx (s x : ℝ) (z : ℂ) : E := p.initial (idx s x) z

lemma cost_nonneg : 0 ≤ p.cost :=
  tsum_nonneg fun i ↦ (p.bound_nonneg i).trans (p.bound_le i)

lemma norm_sum_bound {f : ℕ → E} {s : Finset ℕ} {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ i ∈ s, ‖f i‖ ≤ A*(w.rate^i * p.bound i)) : ‖∑ i ∈ s, f i‖ ≤ A*p.cost := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (p.summable.sum_le_tsum _
    (fun i _ ↦ (p.bound_nonneg i).trans (p.bound_le i))) ha

lemma norm_initial {n : ℕ} {z : ℂ} (h : ∀ i < n, z ∈ w.dom i) : ‖p.initial n z‖ ≤ p.cost := by
  rw [← one_mul p.cost]
  refine p.norm_sum_bound zero_le_one fun i hi ↦ ?_
  simpa using (p.norm_le i z (h i (Finset.mem_range.mp hi))).trans (p.bound_le i)

lemma diff_initial {n : ℕ} {z : ℂ} (h : ∀ i < n, z ∈ w.dom i) :
    DifferentiableAt ℂ (p.initial n) z := by
  unfold initial
  exact DifferentiableAt.fun_sum fun i hi ↦
    (p.holo i).differentiableAt ((w.isOpen_dom i).mem_nhds (h i (Finset.mem_range.mp hi)))

lemma norm_sum_diff {f : ℕ → E} {n m : ℕ} (hn : n ≤ m) {R C : ℝ} (hr : 1 ≤ R) (hc : 0 ≤ C)
    (h : ∀ i < m, R^i * ‖f i‖ ≤ C * (w.rate^i * p.bound i)) :
    ‖(∑ i ∈ Finset.range m, f i) - ∑ i ∈ Finset.range n, f i‖ ≤ C*p.cost / R^n := by
  rw [← Finset.sum_Ico_eq_sub _ hn, ← div_mul_eq_mul_div]
  refine p.norm_sum_bound (div_nonneg hc (pow_nonneg (zero_le_one.trans hr) _)) fun i hi ↦ ?_
  rw [Finset.mem_Ico] at hi
  rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos (zero_lt_one.trans_le hr) _),mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr hi.1) (norm_nonneg _)).trans (h i hi.2)

lemma norm_initial_diff {n m : ℕ} (hn : n ≤ m) {z : ℂ} (h : ∀ i < m, z ∈ w.dom i) :
    ‖p.initial m z - p.initial n z‖ ≤ p.cost / w.rate^n := by
  rw [← one_mul p.cost]
  refine p.norm_sum_diff hn w.grows.le zero_le_one fun i hi ↦ ?_
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left (p.norm_le _ _ (h i hi)) (pow_nonneg (zero_lt_one.trans w.grows).le _)

variable [CompleteSpace E]

lemma norm_value_diff {n : ℕ} {z : ℂ} (h : z ∈ w.common) :
    ‖p.value z - p.initial n z‖ ≤ p.cost / w.rate^n := by
  have hs := (p.summable_norm h).of_norm.hasSum.tendsto_sum_nat
  exact le_of_tendsto ((hs.sub_const (p.initial n z)).norm)
    ((eventually_ge_atTop n).mono fun _ hm ↦ p.norm_initial_diff hm (fun i _ ↦ w.common_subset i h))

/-- When the sum of coefficients vanishes, the coefficients of an initial
segment are uniformly small below any fixed cutoff. -/
lemma coeff_initial_bound (hzero : ∀ a, p.coeff a = 0) {b : ℝ} (hb : 0 ≤ b) :
    ∃ C ≥ (0:ℝ), ∃ R > (1:ℝ), ∀ n a, a < b →
      ‖∑ i ∈ Finset.range n, p.part a i‖ ≤ C / R^n := by
  let R := Real.sqrt w.rate
  have hr : 1 < R := by simpa [R] using Real.sqrt_lt_sqrt zero_le_one w.grows
  have he : R*R = w.rate := Real.mul_self_sqrt (zero_lt_one.trans w.grows).le
  let v := { w with rate := R, grows := hr }
  obtain ⟨K,hk,hK⟩ := v.exp_cost hb
  obtain ⟨D,hd,hD⟩ := Ser.coeff_bound.{u} (b := b) w.base.pos G
  refine ⟨D*K*p.cost, mul_nonneg (mul_pos hd hk).le p.cost_nonneg,R,hr,fun n a ha ↦ ?_⟩
  have h (i : ℕ) : R^i * ‖p.part a i‖ ≤ D*K * (w.rate^i*p.bound i) := by
    have hx : Real.exp (a*(w.core i).L) ≤ K*R^i :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha.le (w.core i).Lpos.le)).trans (hK i)
    have hy : ‖p.part a i‖ ≤ (D*(K*R^i))*p.bound i :=
      (hD (w.core i) le_rfl E (p.restriction i) a ha).trans <|
        mul_le_mul (mul_le_mul_of_nonneg_left hx hd.le) (p.restriction_le _) (norm_nonneg _) (by positivity)
    refine (mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq ?_
    rw [← he, mul_pow]
    ring
  have hs := (p.summable_part_norm a).of_norm.hasSum.tendsto_sum_nat
  have ht := le_of_tendsto ((hs.sub_const (∑ i ∈ Finset.range n, p.part a i)).norm)
    ((eventually_ge_atTop n).mono fun _ hm ↦ p.norm_sum_diff hm hr.le (mul_pos hd hk).le (fun i _ ↦ h i))
  change ‖p.coeff a - _‖ ≤ _ at ht
  simpa [hzero] using ht

end Presentation
end Dulac.Recovery
