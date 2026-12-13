module

public import Dulac.Algebra.Monomial
public import Dulac.ReturnMap.Endpoint

@[expose] public section

/-! # Separated logarithmic scales (6.1) -/

namespace Dulac.Scales

open Dulac.Algebra Dulac.ReturnMap Filter
open scoped Topology NNReal

noncomputable section

abbrev Germ := ℝ → ℝ

def Ratio (u v : Germ) (a : ℝ) := Tendsto (fun t => u t / v t) right (𝓝 a)

def Diverges (u : Germ) := Tendsto u right atTop

theorem Ratio.diverges {u v : Germ} {a : ℝ} (h : Ratio u v a) (ha : 0 < a) (hv : Diverges v) :
    Diverges u := by
  refine (Tendsto.pos_mul_atTop ha h hv).congr' ?_
  filter_upwards [hv.eventually_ne_atTop 0] with t ht
  exact div_mul_cancel₀ _ ht

theorem Ratio.trans {u v w : Germ} {a b : ℝ} (h : Ratio u v a) (k : Ratio v w b) (hv : Diverges v) :
    Ratio u w (a*b) := by
  refine (Tendsto.mul h k).congr' ?_
  filter_upwards [hv.eventually_ne_atTop 0] with t ht
  exact div_mul_div_cancel₀ ht

theorem Ratio.inv {u v : Germ} {a : ℝ} (h : Ratio u v a) (hn : a ≠ 0) : Ratio v u a⁻¹ := by
  simpa only [Ratio,inv_div] using Tendsto.inv₀ h hn

theorem Ratio.refl {u : Germ} (h : Diverges u) : Ratio u u 1 :=
  tendsto_const_nhds.congr' ((h.eventually_ne_atTop 0).mono fun _ hy => (div_self hy).symm)

theorem Ratio.sub {u v w : Germ} {a b : ℝ} (h : Ratio u w a) (k : Ratio v w b) :
    Ratio (u - v) w (a-b) := by simpa [Ratio,sub_div] using Tendsto.sub h k

theorem Ratio.const_mul {u v : Germ} {a : ℝ} (h : Ratio u v a) (c : ℝ) :
    Ratio (fun t => c * u t) v (c*a) := by simpa [Ratio,mul_div_assoc] using Tendsto.const_mul c h

variable {n : ℕ}

def point (L : Fin n → Germ) (t : ℝ) : Point n := fun i => Real.exp (-L i t)

def sumLog (L : Fin n → Germ) (a : Point n) (t : ℝ) : ℝ := ∑ i, a i * L i t

def coeff (a : Exponent n) : Point n := fun i => a i

theorem power_eq (L : Fin n → Germ) (a : Exponent n) (t : ℝ) :
    monomial (point L t) a = Real.exp (-sumLog L (coeff a) t) := by
  rw [monomial_exp (x := point L t) (fun i => Real.exp_pos _) a]
  simp [point, mass, sumLog, coeff, ← Finset.sum_neg_distrib]

structure Ordered (L : Fin n → Germ) : Prop where
  top : ∀ i, Diverges (L i)
  slow : ∀ {i j}, i < j → Ratio (L i) (L j) 0

theorem Ordered.tendsto {L : Fin n → Germ} (h : Ordered L) : Tendsto (point L) right (orthant n) := by
  refine tendsto_orthant_iff.mpr ⟨.of_forall (fun _ _ => Real.exp_pos _), tendsto_pi_nhds.mpr ?_⟩
  exact fun i => (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp (h.top i)

theorem Ordered.rate {L : Fin n → Germ} (h : Ordered L) (a : Point n) (j : Fin n)
    (ha : ∀ i, j < i → a i = 0) : Ratio (sumLog L a) (L j) (a j) := by
  have he (i : Fin n) : Ratio (fun t => a i * L i t) (L j) (if i = j then a j else 0) := by
    rcases lt_trichotomy i j with hi | rfl | hi
    · simpa [hi.ne] using (h.slow hi).const_mul (a i)
    · simpa using (Ratio.refl (h.top i)).const_mul (a i)
    · simp [Ratio,hi.ne',ha _ hi]
  unfold Ratio at he ⊢
  simpa [sumLog,Finset.sum_div] using tendsto_finsetSum Finset.univ (fun i _ => he i)

theorem Ordered.growth {L : Fin n → Germ} (h : Ordered L) (a : Point n)
    (ha : toColex (0 : Point n) < toColex a) : Diverges (sumLog L a) := by
  obtain ⟨j,hj,hp⟩ := ha
  exact (h.rate a j (fun i hi => (hj i hi).symm)).diverges hp (h.top j)

theorem Ordered.separated {L : Fin n → Germ} (h : Ordered L) : Separated right (point L) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    have hi : Ordered (Fin.init L) :=
      ⟨fun i => h.top i.castSucc, fun hij => h.slow hij⟩
    refine ⟨ih hi, fun _ δ hδ a => ?_⟩
    let b : Point (n+1) := Fin.snoc (-(coeff a)) δ
    have hr := h.rate b (Fin.last n) (fun i hi => ((Fin.le_last i).not_gt hi).elim)
    have hg := hr.diverges (by simpa [b] using hδ) (h.top (Fin.last n))
    refine ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp hg).congr' (.of_forall fun t => ?_)
    change Real.exp (-sumLog L b t) = Real.exp (-L (Fin.last n) t)^δ / monomial (point (Fin.init L) t) a
    rw [power_eq, ← Real.exp_mul, ← Real.exp_sub]
    congr 1
    simp only [sumLog, Fin.sum_univ_castSucc, b, Fin.snoc_castSucc, Fin.snoc_last,
      Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, Fin.init]
    ring

/-- A tuple of logarithmic magnitudes ordered from slowest to fastest. -/
structure Graph where
  n : ℕ
  L : Fin n → Germ
  ordered : Ordered L

def Graph.y (G : Graph) := point G.L

theorem Graph.tendsto (G : Graph) : Tendsto G.y right (orthant G.n) := G.ordered.tendsto

theorem Graph.separated (G : Graph) : Separated right G.y := G.ordered.separated

theorem Graph.pos (G : Graph) (t : ℝ) (i : Fin G.n) : 0 < G.y t i := Real.exp_pos _

end
end Dulac.Scales
