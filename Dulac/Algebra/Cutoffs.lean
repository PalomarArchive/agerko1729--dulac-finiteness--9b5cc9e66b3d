module

public import Dulac.Algebra.Basic

@[expose] public section

/-!
# Uniform cutoffs

Orthant part of (C3). A cutoff is allowed to contain additional zero terms.
Only finitely many coefficients up to a given degree can be nonzero germs.
No recovery is assumed here. Two germs with identical cutoffs could still
differ by a flat function.
-/

open Filter Topology
open scoped NNReal

namespace Dulac.Algebra

abbrev Coeff (n : ℕ) := ℝ≥0 → Point n → ℂ

variable {n : ℕ} {f g : Point (n + 1) → ℂ} {c d : Coeff n}

noncomputable def trunc (c : Coeff n) (s : Finset ℝ≥0) (x : Point (n + 1)) : ℂ :=
  ∑ a ∈ s, ((x (Fin.last n) ^ (a : ℝ) : ℝ) : ℂ) * c a (Fin.init x)

/-- Estimate furnished by the normalized remainder in (4.16). -/
def Cutoff (f : Point (n + 1) → ℂ) (c : Coeff n) (b : ℝ≥0) (s : Finset ℝ≥0) : Prop :=
  b ∈ s ∧ (∀ a ∈ s, a ≤ b) ∧
  (∀ a ≤ b, a ∉ s → c a =ᶠ[orthant n] 0) ∧
  ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∀ᶠ x in orthant (n + 1),
    ‖f x - trunc c s x‖ ≤ C * x (Fin.last n) ^ ((b : ℝ) + δ)

def Cutoffs (f : Point (n + 1) → ℂ) (c : Coeff n) : Prop :=
  ∀ b, ∃ s, Cutoff f c b s

/-- If every lower coefficient vanishes, the first nonzero contribution is isolated
with a power saving. This includes the order-zero cutoff. -/
theorem Cutoffs.first_bound (h : Cutoffs f c) (b : ℝ≥0)
    (hb : ∀ a < b, c a =ᶠ[orthant n] 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∀ᶠ x in orthant (n + 1),
      ‖f x - ((x (Fin.last n) ^ (b : ℝ) : ℝ) : ℂ) * c b (Fin.init x)‖ ≤
        C * x (Fin.last n) ^ ((b : ℝ) + δ) := by
  classical
  obtain ⟨s, hbs, hs, _, δ, hδ, C, hC⟩ := h b
  have hlo : ∀ᶠ x in orthant n, ∀ a ∈ s, a ≠ b → c a x = 0 := by
    refine (eventually_all_finset s).2 fun a ha => ?_
    by_cases he : a = b
    · exact Eventually.of_forall fun _ hn => (hn he).elim
    · exact (hb a (lt_of_le_of_ne (hs a ha) he)).mono fun _ hx _ => hx
  refine ⟨δ, hδ, C, ?_⟩
  filter_upwards [hC, tendsto_init.eventually hlo] with x hx he
  unfold trunc at hx
  rwa [Finset.sum_eq_single b (fun a ha hn => by rw [he a ha hn, mul_zero])
    (fun hn => (hn hbs).elim)] at hx

theorem Cutoffs.exists_least (h : Cutoffs f c) (hc : ∃ a, ¬ c a =ᶠ[orthant n] 0) :
    ∃ b, (¬ c b =ᶠ[orthant n] 0) ∧ ∀ a < b, c a =ᶠ[orthant n] 0 := by
  classical
  obtain ⟨A, hA⟩ := hc
  obtain ⟨s, hAs, hs, hout, _⟩ := h A
  let t := s.filter fun a => ¬ c a =ᶠ[orthant n] 0
  have ht : t.Nonempty := ⟨A, Finset.mem_filter.mpr ⟨hAs, hA⟩⟩
  obtain ⟨b, hbt, hmin⟩ := t.exists_min_image id ht
  obtain ⟨hbs, hb⟩ := Finset.mem_filter.mp hbt
  refine ⟨b, hb, fun a ha => ?_⟩
  by_contra he
  have has : a ∈ s := by
    by_contra hn
    exact he (hout a (ha.le.trans (hs b hbs)) hn)
  exact ha.not_ge (hmin a (Finset.mem_filter.mpr ⟨has, he⟩))

/-- The expansion of the zero germ is unique even without a recovery theorem. -/
theorem Cutoffs.zero_coeff (h : Cutoffs f c) (hf : f =ᶠ[orthant (n + 1)] 0) :
    ∀ b, c b =ᶠ[orthant n] 0 := by
  by_contra! hc
  obtain ⟨b, hb, hb'⟩ := h.exists_least hc
  obtain ⟨δ, hδ, C, hC⟩ := h.first_bound b hb'
  obtain ⟨ε, hε, he⟩ := eventually_orthant.1 (hf.and hC)
  apply hb
  refine eventually_orthant.2 ⟨ε, hε, fun x hx => ?_⟩
  have hr : ∀ᶠ y : ℝ in 𝓝[>] 0, ‖c b x‖ ≤ C * y ^ δ := by
    filter_upwards [Ioo_mem_nhdsGT hε] with y hy
    obtain ⟨h0, hrem⟩ := he (Fin.snoc x y) (snoc_mem_box hx hy)
    have hp : 0 < y ^ (b : ℝ) := Real.rpow_pos_of_pos hy.1 _
    rw [h0, Pi.zero_apply, Fin.snoc_last, Fin.init_snoc, zero_sub, norm_neg,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
      Real.rpow_add hy.1, mul_left_comm] at hrem
    exact le_of_mul_le_mul_left hrem hp
  have hz : Tendsto (fun y : ℝ => C * y ^ δ) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa [Real.zero_rpow hδ.ne'] using (ht.rpow_const (Or.inr hδ.le)).const_mul C
  exact norm_le_zero_iff.mp (ge_of_tendsto hz hr)

end Dulac.Algebra
