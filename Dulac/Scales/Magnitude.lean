module

public import Dulac.Scales.Functions

@[expose] public section

/-! # Growth of a Laurent monomial on an ordered graph -/

namespace Dulac.Scales

open Dulac.Algebra Dulac.ReturnMap Filter
open scoped Topology

noncomputable section

namespace Graph
variable (G : Graph) (a b : Exponent G.n)

def mag : Germ := G.pow a / G.pow b

theorem mag_pos (t : ℝ) : 0 < G.mag a b t := div_pos (G.pow_pos _ _) (G.pow_pos _ _)

theorem mag_exp (t : ℝ) : G.mag a b t = Real.exp (sumLog G.L (coeff b - coeff a) t) := by
  simp only [mag,Pi.div_apply,pow,y,power_eq,← Real.exp_sub,sumLog,Pi.sub_apply,
    sub_mul,Finset.sum_sub_distrib]
  congr 1
  ring

theorem growth_mag (h : toColex a < toColex b) :
    ∃ j, ∃ c > 0, Ratio (sumLog G.L (coeff b - coeff a)) (G.L j) c := by
  obtain ⟨j,hj,hp⟩ := h
  change a j < b j at hp
  change ∀ i, j < i → a i = b i at hj
  refine ⟨j,(b j : ℝ) - a j,sub_pos.mpr hp,G.ordered.rate _ _ ?_⟩
  intro i hi
  simp [coeff,hj i hi]

theorem mag_top (h : toColex a < toColex b) : Diverges (G.mag a b) := by
  obtain ⟨i,_,hc,hr⟩ := G.growth_mag _ _ h
  exact (Real.tendsto_exp_atTop.comp (hr.diverges hc (G.ordered.top _))).congr'
    (.of_forall fun t => (G.mag_exp _ _ _).symm)

theorem mag_zero (h : toColex b < toColex a) : Tendsto (G.mag a b) right (𝓝 0) := by
  refine (tendsto_inv_atTop_zero.comp (G.mag_top _ _ h)).congr' (.of_forall fun t => ?_)
  exact inv_div _ _

@[simp] theorem mag_self : G.mag a a = 1 := funext fun _ => div_self (G.pow_pos _ _).ne'

theorem mag_div (e d : Exponent G.n) : G.mag a b / G.mag e d = G.mag (a+d) (b+e) := by
  funext t
  simp only [mag,Pi.div_apply,pow_add]
  field_simp

theorem slowest (i : Fin G.n) (hi : i.val = 0) (h : toColex a < toColex b) :
    Ratio (G.L i) (G.mag a b) 0 := by
  let u := sumLog G.L (coeff b - coeff a)
  obtain ⟨j,c,hc,hr⟩ := G.growth_mag _ _ h
  have hu : Diverges u := hr.diverges hc (G.ordered.top _)
  have he : Ratio u (G.mag a b) 0 := by
    refine ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hu).congr' (.of_forall fun t => ?_)
    simp [mag_exp,Real.exp_neg,div_eq_mul_inv,u]
  have hh : Ratio (G.L j) (G.mag a b) 0 := by simpa using (hr.inv hc.ne').trans he hu
  rcases (show i ≤ j by omega).eq_or_lt with rfl | hlt
  · exact hh
  · simpa using (G.ordered.slow hlt).trans hh (G.ordered.top _)

end Graph

variable {G : Graph} {f : Germ} {a b : Exponent G.n} {c : ℝ}

theorem ofReal_limit {f : Germ} {c : ℂ} (h : Tendsto (fun t => (f t : ℂ)) right (𝓝 c)) :
    (c.re : ℂ) = c ∧ Tendsto f right (𝓝 c.re) := by
  have hr : Tendsto f right (𝓝 c.re) := Complex.continuous_re.continuousAt.tendsto.comp h
  exact ⟨tendsto_nhds_unique (Complex.continuous_ofReal.continuousAt.tendsto.comp hr) h,hr⟩

/-- For a specified numerator its leading exponent is a lower bound
on the entire support, and the quotient has a real leading value. -/
theorem leading {U : Point G.n → ℂ} (hU : InChamber U)
    (he : ∀ᶠ t in right, U (G.y t) = (G.pow b t * f t : ℝ)) (hn : ¬ f =ᶠ[right] 0) :
    ∃ a c, c ≠ 0 ∧ Ratio f (G.mag a b) c ∧
      ∀ d, hU.expansion d ≠ 0 → toColex a ≤ toColex d := by
  have hu : ¬ U =ᶠ[orthant G.n] 0 := by
    intro h
    apply hn
    filter_upwards [he,G.tendsto.eventually h] with t ht he
    have hz : G.pow b t * f t = 0 := Complex.ofReal_eq_zero.mp (ht.symm.trans he)
    exact (mul_eq_zero.mp hz).resolve_left (G.pow_pos _ _).ne'
  obtain ⟨a,ha,hlo,hlim⟩ := hU.leading hu
  have ht : Tendsto (fun t => ((f t / G.mag a b t : ℝ) : ℂ)) right (𝓝 (hU.expansion a)) := by
    refine (hlim G.tendsto G.separated).congr' ?_
    filter_upwards [he] with t ht
    rw [ht,← Complex.ofReal_div]
    congr 1
    change G.pow b t * f t / G.pow a t = f t / (G.pow a t / G.pow b t)
    field_simp
  obtain ⟨hc,hr⟩ := ofReal_limit ht
  exact ⟨a,_,fun h => ha (by rw [← hc,h,Complex.ofReal_zero]),hr,hlo⟩

theorem Rep.leading (h : Rep G f) (hn : ¬ f =ᶠ[right] 0) :
    ∃ a b c, c ≠ 0 ∧ Ratio f (G.mag a b) c := by
  obtain ⟨b,U,hU,he⟩ := h
  obtain ⟨a,c,hc,ht,_⟩ := Scales.leading hU he hn
  exact ⟨a,b,c,hc,ht⟩

theorem Ratio.limit {f g : Germ} {c b : ℝ} (h : Ratio f g c) (hg : Tendsto g right (𝓝 b))
    (hn : ∀ᶠ t in right, g t ≠ 0) : Tendsto f right (𝓝 (c*b)) :=
  (Tendsto.mul h hg).congr' (hn.mono fun _ ht => div_mul_cancel₀ _ ht)

theorem bounded_order (h : Ratio f (G.mag a b) c) (hc : c ≠ 0) {k : ℝ}
    (hf : Tendsto f right (𝓝 k)) : toColex b ≤ toColex a :=
  le_of_not_gt fun hh => hc (tendsto_nhds_unique h (hf.div_atTop (G.mag_top _ _ hh)))

end
end Dulac.Scales
