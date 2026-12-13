module

public import Dulac.ReturnMap.PairLetter

@[expose] public section

/-! # The leading power of a balanced bracket (Lemma 6.23) -/

namespace Dulac.ReturnMap

open Function Filter
open scoped Topology

noncomputable section

def PowerRate (f : Map) := ∃ r > (0 : ℝ), ∃ c > (0 : ℝ), Tendsto (fun x => f x / x^r) right (𝓝 c)

variable {f g u v : Map}

theorem PowerRate.id : PowerRate id := by
  refine ⟨1,one_pos,1,one_pos,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  simp [(show 0 < x from hx).ne']

theorem PowerRate.comp (hf : PowerRate f) (hg : PowerRate g) (ht : Tendsto g right right) :
    PowerRate (f ∘ g) := by
  obtain ⟨r,hr,c,hc,hf⟩ := hf
  obtain ⟨s,hs,d,hd,hg⟩ := hg
  refine ⟨s*r,mul_pos hs hr,c*d^r,mul_pos hc (Real.rpow_pos_of_pos hd _),
    ((hf.comp ht).mul (hg.rpow_const (.inl hd.ne'))).congr' ?_⟩
  filter_upwards [eventually_mem_nhdsWithin,ht.eventually eventually_mem_nhdsWithin] with x hx hy
  change f (g x) / g x^r * (g x / x^s)^r = f (g x) / x^(s*r)
  rw [Real.div_rpow hy.le (Real.rpow_nonneg hx.le _),Real.rpow_mul hx.le,
    div_mul_div_cancel₀ (Real.rpow_pos_of_pos hy _).ne']

theorem PowerRate.log_ratio (h : PowerRate f) (ht : Tendsto f right right) :
    ∃ r > (0 : ℝ), Tendsto (fun x => level 1 (f x) / level 1 x) right (𝓝 r) := by
  obtain ⟨r,hr,c,hc,hf⟩ := h
  have h0 := (hf.log hc.ne').div_atTop (level_tends 1)
  have hlim := h0.const_sub r
  rw [sub_zero] at hlim
  refine ⟨r,hr,hlim.congr' ?_⟩
  filter_upwards [eventually_mem_nhdsWithin,ht.eventually eventually_mem_nhdsWithin,
    (level_tends 1).eventually_ne_atTop 0] with t ht hf hn
  rw [Real.log_div hf.ne' (Real.rpow_pos_of_pos ht _).ne',Real.log_rpow ht]
  field_simp
  simp only [level_one]
  ring

theorem PowerRate.after_pair (h : PowerRate u) (ht : Tendsto u right right) (P : Paired f)
    (hf : Tendsto f right right) :
    ∃ a > (0 : ℝ), Tendsto (fun t => level 1 (u (f t)) * t^P.A.k) right (𝓝 a) := by
  obtain ⟨r,hr,hl⟩ := h.log_ratio ht
  refine ⟨_,mul_pos hr P.A.lead,((hl.comp hf).mul P.lead).congr' ?_⟩
  filter_upwards [((level_tends 1).comp hf).eventually_ne_atTop 0] with t ht
  simp only [comp_apply,Real.rpow_natCast] at ht ⊢
  rw [← mul_assoc,div_mul_cancel₀ _ ht]

/-- The latter passage has a *real* inverse. Its leading unit is
identified before solving any complex implicit equation. -/
theorem Paired.inverse_rate (P : Paired f) {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a)
    (hu : Tendsto u right right) (hv : Tendsto v right right)
    (he : ∀ᶠ t in right, f (v t) = u t)
    (hlim : Tendsto (fun t => level 1 (u t) * t^k) right (𝓝 a)) : PowerRate v := by
  have hy := (P.lead.comp hv).div hlim ha.ne'
  have hy' : Tendsto (fun t => (v t)^(P.A.k : ℝ) / t^(k : ℝ)) right (𝓝 (P.A.a/a)) := by
    refine hy.congr' ?_
    filter_upwards [he,((level_tends 1).comp hu).eventually_ne_atTop 0] with t he hn
    simp only [Pi.div_apply,comp_apply,he,Real.rpow_natCast] at hn ⊢
    exact mul_div_mul_left _ _ hn
  have hk' : 0 < (P.A.k : ℝ) := by exact_mod_cast P.A.rank
  have hp := div_pos P.A.lead ha
  let d := (P.A.k : ℝ)⁻¹
  refine ⟨(k : ℝ)*d,mul_pos (Nat.cast_pos.mpr hk) (inv_pos.mpr hk'),(P.A.a/a)^d,
    Real.rpow_pos_of_pos hp _,(hy'.rpow_const (.inl hp.ne')).congr' ?_⟩
  filter_upwards [eventually_mem_nhdsWithin,hv.eventually eventually_mem_nhdsWithin] with t ht hv
  rw [Real.div_rpow (Real.rpow_nonneg hv.le _) (Real.rpow_nonneg ht.le _), ← Real.rpow_mul hv.le,
    ← Real.rpow_mul ht.le,show (P.A.k : ℝ)*d = 1 from mul_inv_cancel₀ hk'.ne', Real.rpow_one]

end
end Dulac.ReturnMap
