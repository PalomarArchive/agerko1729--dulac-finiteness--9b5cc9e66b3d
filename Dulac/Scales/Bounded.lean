module

public import Dulac.Scales.Weights
public import Dulac.Scales.Magnitude
public import Dulac.Algebra.Collection

@[expose] public section

/-! # Bounded representatives via shearing and division (Theorem 6.7) -/

namespace Dulac.Scales

open Dulac.Algebra Dulac.ReturnMap Filter Function
open scoped Topology

noncomputable section

variable {G : Graph} {f : Germ} {a b : Exponent G.n} {c : ℝ}

/-- Every possible collision after the shear comes from a grid point
above the lower bound. This uses the actual collected expansion. -/
theorem clear_grid {n : ℕ} {U : Point n → ℂ} (hU : InChamber U) (b : Exponent n)
    (h : ∀ d, hU.expansion d ≠ 0 → toColex b ≤ toColex d) :
    ∃ w, InChamber (quotient (transfer (row w) b) (U ∘ mapInput (row w) 1)) := by
  obtain ⟨w,hw⟩ := grid_weights hU.choose.grids b
  let M := row w
  have hm : ∀ i, ∃ j, 0 < M i j := fun i => ⟨i,by simp [M]⟩
  have hc : ∀ i, 0 < (1 : Point n) i := fun _ => zero_lt_one
  refine ⟨w,(hU.monomial M hm hc).divide _ fun d hd => ?_⟩
  rw [hU.collect M hm hU.choose_spec hc] at hd
  by_contra hn
  apply hd
  refine Finset.sum_eq_zero fun e he => ?_
  obtain ⟨he,hM⟩ := (mem_fibre _ _ _).mp he
  have hz : hU.expansion e = 0 := by
    by_contra hne
    exact hn ((hw _ he (h e hne)).trans_eq hM)
  rw [hz,mul_zero]

theorem Rep.bounded (h : Rep G f) (hG : Anchored G) (ht : Tendsto f right (𝓝 c)) :
    Achieves G (fun H => Reg H f) := by
  by_cases hf : f =ᶠ[right] 0
  · exact hG.achieve ((Reg.const G 0).congr hf.symm)
  obtain ⟨b,U,hU,he⟩ := h
  obtain ⟨a,k,hk,hf,hle⟩ := Scales.leading hU he hf
  have hlo := bounded_order hf hk ht
  obtain ⟨w,hw⟩ := clear_grid hU b (fun d hd => hlo.trans (hle d hd))
  let H := G.shear w
  have hM := G.sheared w
  refine ⟨H,⟨_,hM⟩,hG.shear w,_,hw,?_⟩
  filter_upwards [he] with t hu
  change U (mapInput (row w) 1 (H.y t)) / (H.pow (transfer (row w) b) t : ℂ) = _
  erw [hM.map,← hM.pow,hu,Pi.mul_apply,← Complex.ofReal_div,mul_div_cancel_left₀ _ (G.pow_pos b t).ne']

theorem Rep.div_mag (h : Rep G f) (a b : Exponent G.n) : Rep G (f / G.mag a b) := by
  refine ((h.mul (Rep.inv_power G a)).mul (Reg.power G b).rep).congr (.of_forall fun t => ?_)
  simp only [Pi.mul_apply,Pi.inv_apply,Graph.mag,Pi.div_apply]
  field_simp

theorem Graph.pow_quotient (H : Graph) (a b : Exponent H.n) (hab : b ≤ a) :
    H.mag a b = H.pow (a-b) := by
  funext t
  apply (div_eq_iff (H.pow_pos _ _).ne').mpr
  have he : a - b + b = a := funext fun i => tsub_add_cancel_of_le (hab i)
  rw [← H.pow_add,he]

theorem Graph.monomialize (G : Graph) (hG : Anchored G) (a b : Exponent G.n)
    (h : toColex b ≤ toColex a) :
    Achieves G (fun H => ∃ d, G.mag a b = H.pow d) := by
  obtain ⟨w,hw⟩ := pair_weights a b h
  have hm := G.sheared w
  refine ⟨_,⟨_,hm⟩,hG.shear w,transfer (row w) a - transfer (row w) b,?_⟩
  rw [Graph.mag,hm.pow a,hm.pow b]
  exact (G.shear w).pow_quotient _ _ hw

theorem Ratio.positive {f g : Germ} {c : ℝ} (h : Ratio f g c)
    (hp : ∀ᶠ t in right, 0 < f t) (hg : ∀ᶠ t in right, 0 < g t) (hn : c ≠ 0) : 0 < c :=
  lt_of_le_of_ne (ge_of_tendsto h ((hp.and hg).mono fun _ he => (div_pos he.1 he.2).le)) hn.symm

/-- After a finite refinement a positive germ tending to zero has
a nonconstant monomial prefactor and a unit of positive constant. -/
def Factored (G : Graph) (f : Germ) : Prop :=
  ∃ a : Exponent G.n, a ≠ 0 ∧ ∃ U : Germ, Reg G U ∧
    (∃ c > 0, Tendsto U right (𝓝 c)) ∧ f =ᶠ[right] G.pow a * U

theorem Rep.factor (h : Rep G f) (hG : Anchored G) (ht : Tendsto f right right) :
    Achieves G (fun H => Factored H f) := by
  have hp : ∀ᶠ t in right, 0 < f t := ht.eventually self_mem_nhdsWithin
  have hf := ht.mono_right nhdsWithin_le_nhds
  obtain ⟨a,b,c,hc,hr⟩ := h.leading (fun he => by
    obtain ⟨t,hp,he⟩ := (hp.and he).exists
    exact hp.ne' he)
  have hc' := hr.positive hp (.of_forall (G.mag_pos _ _)) hc
  have hlo := bounded_order hr hc hf
  refine (G.monomialize hG a b hlo).bind fun H hH ha ⟨d,hd⟩ => ?_
  let U := f / G.mag a b
  obtain ⟨J,⟨M,hM⟩,hJ,hu⟩ := (hH.rep (h.div_mag a b)).bounded ha hr
  have he := hd.trans (hM.pow d)
  have heu : f =ᶠ[right] J.pow (transfer M d) * U := .of_forall fun t => by
    simp only [Pi.mul_apply,U,Pi.div_apply,← he]
    exact (mul_div_cancel₀ _ (G.mag_pos _ _ _).ne').symm
  have hn : transfer M d ≠ 0 := by
    intro hn
    have heq : f =ᶠ[right] U := by filter_upwards [heu] with t ht; simpa [hn] using ht
    exact hc (tendsto_nhds_unique hr (hf.congr' heq))
  exact ⟨J,⟨M,hM⟩,hJ,_,hn,U,hu,⟨c,hc',hr⟩,heu⟩

end
end Dulac.Scales
