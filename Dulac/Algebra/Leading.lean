module

public import Dulac.Algebra.Cutoffs

@[expose] public section

/-!
# Leading values on separated positive curves (Lemma 4.18)

This section isolates exactly the analytic input used in the proof. A recursive
expansion needs uniform cutoffs in its last coordinate and recovery from that
coordinate's coefficient germs, at each stage including all lower dimensional faces.
No assertion about the existence of such expansions for a given analytic class is
implicit in these results.
-/

open Filter Topology
open scoped NNReal

namespace Dulac.Algebra

/-- Orthant consequences of (C2) and (C3) required by the extraction argument.
`detect` is one-coordinate quasianalyticity. -/
inductive Expands : {n : ℕ} → (Point n → ℂ) → (Exponent n → ℂ) → Prop
  | nil {f : Point 0 → ℂ} {F : Exponent 0 → ℂ} (h : f 0 = F 0) : Expands f F
  | snoc {n} {f : Point (n + 1) → ℂ} {F : Exponent (n + 1) → ℂ} (c : Coeff n)
    (cut : Cutoffs f c)
    (detect : (∀ a, c a =ᶠ[orthant n] 0) → f =ᶠ[orthant (n + 1)] 0)
    (faces : ∀ a, Expands (c a) (fun α => F (Fin.snoc α a))) : Expands f F

variable {n : ℕ} {f : Point n → ℂ} {F : Exponent n → ℂ}

/-- Recovery from the full expansion by iterating one-coordinate recovery. -/
theorem Expands.zero_iff (h : Expands f F) : f =ᶠ[orthant n] 0 ↔ ∀ α, F α = 0 := by
  induction h with
  | @nil f F hf =>
    constructor
    · intro h α
      obtain ⟨x, hx⟩ := h.exists
      rw [Subsingleton.elim α 0, ← hf, ← Subsingleton.elim x 0]
      exact hx
    · intro h
      exact Eventually.of_forall fun x => by rw [Subsingleton.elim x 0, hf, h]; rfl
  | @snoc n f F c cut detect faces ih =>
    constructor
    · intro h α
      have hc := cut.zero_coeff h (α (Fin.last n))
      simpa only [Fin.snoc_init_self] using (ih _).1 hc (Fin.init α)
    · intro h
      exact detect fun a => (ih a).2 fun α => h (Fin.snoc α a)

/-- The full constant is the limit uniformly as all independent variables approach
the origin. No separation of scales is needed. -/
theorem Expands.tendsto (h : Expands f F) : Tendsto f (orthant n) (𝓝 (F 0)) := by
  induction h with
  | @nil f F hf =>
    exact tendsto_const_nhds.congr' <|
      Eventually.of_forall fun x => by rw [Subsingleton.elim x 0, hf]
  | @snoc n f F c cut detect faces ih =>
    obtain ⟨δ, hδ, C, hC⟩ := cut.first_bound 0 (fun _ ha => (not_lt_of_ge zero_le ha).elim)
    have hr : Tendsto (fun x => f x - c 0 (Fin.init x)) (orthant (n + 1)) (𝓝 0) := by
      apply squeeze_zero_norm' (a := fun x => C * x (Fin.last n) ^ δ)
      · simpa using hC
      · simpa [Real.zero_rpow hδ.ne'] using
          ((tendsto_coord (Fin.last n)).rpow_const (Or.inr hδ.le)).const_mul C
    have h0 : (Fin.snoc (0 : Exponent n) 0 : Exponent (n + 1)) = 0 :=
      Fin.snoc_init_self (0 : Exponent (n + 1))
    simpa only [Function.comp_apply, h0, sub_add_cancel, zero_add] using
      hr.add ((ih 0).comp tendsto_init)

/-- One step of (4.46)–(4.48). Divide *after* pulling back the uniform bound. -/
theorem Cutoffs.tendsto_normalized {f : Point (n + 1) → ℂ} {c : Coeff n} (h : Cutoffs f c)
    {b : ℝ≥0} (hb : ∀ a < b, c a =ᶠ[orthant n] 0) {S : Type*} {l : Filter S}
    {t : S → Point (n + 1)} (ht : Tendsto t l (orthant (n + 1))) (hs : Separated l t)
    {α : Exponent n} {u : ℂ}
    (hc : Tendsto (fun s => c b (Fin.init (t s)) / (monomial (Fin.init (t s)) α : ℂ)) l (𝓝 u)) :
    Tendsto (fun s => f (t s) / (monomial (t s) (Fin.snoc α b) : ℂ)) l (𝓝 u) := by
  obtain ⟨δ, hδ, C, hC⟩ := h.first_bound b hb
  let z := fun s => f (t s) / (monomial (t s) (Fin.snoc α b) : ℂ)
  let w := fun s => c b (Fin.init (t s)) / (monomial (Fin.init (t s)) α : ℂ)
  have hr : Tendsto (fun s => z s - w s) l (𝓝 0) := by
    apply squeeze_zero_norm'
      (a := fun s => C * (t s (Fin.last n) ^ δ / monomial (Fin.init (t s)) α))
    · filter_upwards [ht.eventually (eventually_pos _), ht.eventually hC] with s hp he
      have hP : 0 < monomial (Fin.init (t s)) α := monomial_pos (fun i => hp i.castSucc) _
      have hQ := Real.rpow_pos_of_pos (hp (Fin.last n)) (b : ℝ)
      have hPc : (monomial (Fin.init (t s)) α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP.ne'
      have hQc : ((t s (Fin.last n) ^ (b : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ.ne'
      have hid : z s - w s =
          (f (t s) - ((t s (Fin.last n) ^ (b : ℝ) : ℝ) : ℂ) * c b (Fin.init (t s))) /
          (monomial (t s) (Fin.snoc α b) : ℂ) := by
        unfold z w
        rw [monomial_snoc, Complex.ofReal_mul]
        field_simp
      rw [hid, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (monomial_pos hp _),
        monomial_snoc, div_le_iff₀ (mul_pos hP hQ)]
      rw [Real.rpow_add (hp (Fin.last n))] at he
      convert he using 1
      field_simp
    · simpa only [mul_zero] using (hs.tendsto_div ht hδ α).const_mul C
  change Tendsto w l (𝓝 u) at hc
  change Tendsto z l (𝓝 u)
  simpa only [sub_add_cancel, zero_add] using hr.add hc

/-- The first exponent, in *reverse lexicographic* order, is independent of
the choice of positive separated curve. The quotient converges to its nonzero
complex coefficient. -/
theorem Expands.leading (h : Expands f F) (hf : ¬ f =ᶠ[orthant n] 0) :
    ∃ α, F α ≠ 0 ∧ (∀ β, F β ≠ 0 → toColex α ≤ toColex β) ∧
      ∀ {S : Type*} {l : Filter S} {t : S → Point n}, Tendsto t l (orthant n) →
        Separated l t → Tendsto (fun s => f (t s) / (monomial (t s) α : ℂ)) l (𝓝 (F α)) := by
  induction h with
  | @nil f F h =>
    have hne : F 0 ≠ 0 := by
      intro e
      exact hf ((Expands.nil h).zero_iff.mpr fun α => by rw [Subsingleton.elim α 0, e])
    refine ⟨0, hne, fun β _ => by rw [Subsingleton.elim β 0], ?_⟩
    intro S l t ht _
    simpa only [monomial_nil, Complex.ofReal_one, div_one, Function.comp_def] using
      (Expands.nil h).tendsto.comp ht
  | @snoc n f F c cut detect faces ih =>
    have hex : ∃ a, ¬ c a =ᶠ[orthant n] 0 := by
      by_contra! hc
      exact hf (detect hc)
    obtain ⟨b, hb, hlo⟩ := cut.exists_least hex
    obtain ⟨α, hα, hmin, hr⟩ := ih b hb
    refine ⟨Fin.snoc α b, hα, ?_, ?_⟩
    · intro β hβ
      generalize ha : β (Fin.last n) = a
      have he : β = Fin.snoc (Fin.init β) a := by rw [← ha, Fin.snoc_init_self]
      rw [he] at hβ ⊢
      rcases lt_trichotomy b a with hlt | rfl | hlt
      · exact (colex_snoc_lt hlt).le
      · exact colex_snoc_le b (hmin _ hβ)
      · exact (hβ ((faces a).zero_iff.1 (hlo a hlt) _)).elim
    · intro S l t ht hs
      exact cut.tendsto_normalized hlo ht hs (hr (tendsto_init.comp ht) hs.1)

/-- A nonzero complex leading coefficient of an eventually real displacement
on a positive graph is itself real and gives the strict sign. -/
theorem sign_of_tendsto_div {S : Type*} {l : Filter S} [l.NeBot]
    {u : S → ℂ} {v : S → ℝ} {c : ℂ} (hc : c ≠ 0) (hv : ∀ᶠ s in l, 0 < v s)
    (hr : ∀ᶠ s in l, (u s).im = 0) (hu : Tendsto (fun s => u s / (v s : ℂ)) l (𝓝 c)) :
    c.im = 0 ∧
      ((0 < c.re ∧ ∀ᶠ s in l, 0 < (u s).re) ∨ (c.re < 0 ∧ ∀ᶠ s in l, (u s).re < 0)) := by
  have him : c.im = 0 := by
    apply tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hu)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hr] with s hs
    simp [Complex.div_ofReal_im, hs]
  have hre : c.re ≠ 0 := fun h => hc (Complex.ext h him)
  have hu' : Tendsto (fun s => (u s).re / v s) l (𝓝 c.re) := by
    simpa only [Function.comp_def, Complex.div_ofReal_re] using
      (Complex.continuous_re.tendsto _).comp hu
  refine ⟨him, ?_⟩
  rcases lt_or_gt_of_ne hre with hneg | hpos
  · refine Or.inr ⟨hneg, ?_⟩
    filter_upwards [hv, hu'.eventually (gt_mem_nhds hneg)] with s hv' hu''
    simpa only [zero_mul] using (div_lt_iff₀ hv').mp hu''
  · refine Or.inl ⟨hpos, ?_⟩
    filter_upwards [hv, hu'.eventually (lt_mem_nhds hpos)] with s hv' hu''
    simpa only [zero_mul] using (lt_div_iff₀ hv').mp hu''

theorem Expands.trichotomy {S : Type*} {l : Filter S} [l.NeBot] {t : S → Point n}
    (h : Expands f F) (ht : Tendsto t l (orthant n)) (hs : Separated l t)
    (hr : ∀ᶠ s in l, (f (t s)).im = 0) :
    f =ᶠ[orthant n] 0 ∨ (∀ᶠ s in l, 0 < (f (t s)).re) ∨ (∀ᶠ s in l, (f (t s)).re < 0) := by
  by_cases hf : f =ᶠ[orthant n] 0
  · exact Or.inl hf
  obtain ⟨α, ha, _, hl⟩ := h.leading hf
  have hp := (ht.eventually (eventually_pos n)).mono fun _ h => monomial_pos h α
  exact Or.inr ((sign_of_tendsto_div ha hp hr (hl ht hs)).2.imp And.right And.right)

/-- Vanishing along one separated curve forces the germ to vanish identically. -/
theorem Expands.zero_of_frequently {S : Type*} {l : Filter S} {t : S → Point n}
    (h : Expands f F) (ht : Tendsto t l (orthant n)) (hs : Separated l t)
    (hz : ∃ᶠ s in l, f (t s) = 0) : f =ᶠ[orthant n] 0 := by
  by_contra hf
  obtain ⟨α, ha, _, hl⟩ := h.leading hf
  apply hz
  filter_upwards [(hl ht hs).eventually_ne ha] with s he h0
  exact he (by rw [h0, zero_div])

end Dulac.Algebra
