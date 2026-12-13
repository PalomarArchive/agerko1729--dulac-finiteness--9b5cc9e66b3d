module

public import Dulac.Recovery.Upgrade

@[expose] public section

/-!
# Harmonic exponential weights on a strip

The real part of `exp(π z / (2W))` vanishes exactly at the lateral
edges of the strip of half-width `W`. On a narrower strip it grows
at the same exponential rate as on the central line.
-/

noncomputable section

open Set Filter

namespace Dulac.Recovery

/-- An angular strip on the logarithmic cover. -/
structure Strip where
  W : ℝ
  pos : 0 < W

namespace Strip

variable (S : Strip) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def slab : Slab where
  dom := {z | |z.im| < S.W}
  hOpen := isOpen_lt Complex.continuous_im.abs continuous_const
  H := id
  diff _ _ := differentiableAt_id

@[simp] lemma level (z : ℂ) : S.slab.level z = z.re := rfl

lemma angle {x : ℝ} {z : ℂ} (hz : z ∈ S.slab.band x) : |z.im| ≤ S.W :=
  closure_minimal (fun (y : ℂ) h ↦ (show |y.im| < S.W from h).le)
    (isClosed_le Complex.continuous_im.abs continuous_const) hz.1

def freq : ℝ := (Real.pi / 2) / S.W

lemma freq_pos : 0 < S.freq := div_pos (half_pos Real.pi_pos) S.pos

lemma freq_mul : S.freq * S.W = Real.pi/2 := div_mul_cancel₀ _ S.pos.ne'

def F (z : ℂ) : ℂ := Complex.exp ((S.freq:ℂ)*z)

def N (x : ℝ) : ℝ := Real.exp (S.freq*x)

lemma F_re (z : ℂ) : (S.F z).re = S.N z.re * Real.cos (S.freq * |z.im|) := by
  rw [show S.freq * |z.im| = |S.freq*z.im| by simp [abs_mul,abs_of_pos S.freq_pos],Real.cos_abs]
  simp [F,N,Complex.exp_re,Complex.mul_re,Complex.mul_im]

lemma F_le (z : ℂ) : (S.F z).re ≤ S.N z.re := by
  rw [F_re]
  exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.cos_le_one _)

/-- At a sufficiently large fixed distance from a left edge, we have
a uniform gain on a narrower strip. -/
lemma interior {V : ℝ} (hv : 0 ≤ V) (hV : V < S.W) :
    ∃ m : ℕ, ∀ z : ℂ, |z.im| ≤ V →
      S.N (z.re - m) ≤ (S.F z).re - S.N (z.re - m) := by
  have hb := S.freq_pos
  have h₁ := mul_nonneg hb.le hv
  have h₂ : S.freq*V < Real.pi/2 := (mul_lt_mul_of_pos_left hV hb).trans_eq S.freq_mul
  have hc : 0 < Real.cos (S.freq*V) := Real.cos_pos_of_mem_Ioo ⟨by linarith,h₂⟩
  obtain ⟨m,hm⟩ := eventual_nat (exp_grows hb (2/Real.cos (S.freq*V))) 0
  refine ⟨m,fun z hz ↦ ?_⟩
  have hh := hm m le_rfl
  rw [zero_add,div_le_iff₀ hc] at hh
  have hj := Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hb.le (abs_nonneg z.im))
    (show S.freq*V ≤ Real.pi by linarith) (mul_le_mul_of_nonneg_left hz hb.le)
  have he : S.N z.re = S.N (z.re-m)*Real.exp (S.freq*m) := by
    rw [N,N,← Real.exp_add]; congr 1; ring
  have h := (mul_le_mul_of_nonneg_left hh (show 0 ≤ S.N (z.re-m) from Real.exp_nonneg _))
  rw [← mul_assoc,← he] at h
  rw [F_re]
  linarith [mul_le_mul_of_nonneg_left hj (show 0 ≤ S.N z.re from Real.exp_nonneg _)]

lemma control {err : ℝ → ℝ} {f : ℝ → ℂ → E} {x : ℝ}
    (hd : ∀ z ∈ S.slab.band x, DifferentiableAt ℂ (f x) z)
    (hbd : ∀ z ∈ S.slab.band x, ‖f x z‖ ≤ 1)
    (hj : ∀ z ∈ S.slab.dom, z.re ∈ Icc x (x+1) → ‖f (x+1) z - f x z‖ ≤ err x) :
    S.slab.Control S.F f S.N err S.freq x := by
  refine ⟨?_,hd,?_,hbd,?_,?_,?_,hj⟩
  · intro z _; unfold F; fun_prop
  · intro z hz
    exact (S.F_le z).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz.2.2 S.freq_pos.le))
  · intro z _ hz; rw [level] at hz; rw [← hz]; exact S.F_le z
  · intro z hz hn
    have he : |z.im| = S.W := (S.angle hz).antisymm (le_of_not_gt hn)
    rw [F_re,he,freq_mul,Real.cos_pi_div_two,mul_zero]
  · refine ⟨|x|+2+S.W,fun z hz hR ↦ ?_⟩
    have hr : z.re ∈ Icc (x-1) (x+1) := hz.2
    have h : |z.re| ≤ |x|+1 :=
      abs_le.mpr ⟨by linarith [neg_abs_le x,hr.1],by linarith [le_abs_self x,hr.2]⟩
    linarith [Complex.norm_le_abs_re_add_abs_im z,S.angle hz]

omit [NormedSpace ℂ E] in
lemma flat {f : ℝ → ℂ → E} {r : ℝ} (hr : S.freq < r)
    (hf : ∀ᶠ x : ℝ in atTop, ∀ z : ℂ, |z.im| ≤ S.W → z.re = x → ‖f x z‖ ≤ small r x) :
    S.slab.Flat S.F f := by
  intro B hb
  filter_upwards [hf,dominates_exp hr B] with x hx hm z hz he
  have he' : z.re = x := he
  have hn : B*(S.F z).re ≤ Real.exp (r*x) := by
    refine (mul_le_mul_of_nonneg_left (S.F_le z) hb.le).trans ?_
    rwa [he']
  exact (hx z (show |z.im| < S.W from hz).le he').trans (Real.exp_le_exp.mpr (by linarith))

lemma upgrade {f : ℝ → ℂ → E} {V q r : ℝ} (hv : 0 ≤ V) (hV : V < S.W)
    (hq : S.freq < q) (hr : 0 < r) (hrq : r < q)
    (hc : ∀ᶠ x : ℝ in atTop, S.slab.Control S.F f S.N (small q) S.freq x)
    (hf : S.slab.Flat S.F f) :
    ∀ᶠ x : ℝ in atTop, ∀ z : ℂ, |z.im| ≤ V → z.re = x → ‖f x z‖ ≤ small r x := by
  obtain ⟨m,hm⟩ := S.interior hv hV
  obtain ⟨a,ha,ha'⟩ := exists_between (max_lt hq hrq)
  have h := S.slab.upgrade (a := a-S.freq) (c := S.freq) (hr.trans hrq)
    (by linarith [le_max_left S.freq r]) hr (by linarith) (by linarith [le_max_right S.freq r])
    (Eventually.of_forall fun _ ↦ Real.exp_nonneg _) hc hf m
  filter_upwards [h] with x hx z hz he
  apply hx z (hz.trans_lt hV) he
  rw [← he]
  exact hm z hz

/-- With no seam errors the multiplier is arbitrary, forcing exact vanishing. -/
lemma vanish {f : ℂ → E} {V : ℝ} (hv : 0 ≤ V) (hV : V < S.W)
    (hc : ∀ᶠ x : ℝ in atTop, S.slab.Control S.F (fun _ ↦ f) S.N (fun _ ↦ 0) S.freq x)
    (hf : S.slab.Flat S.F (fun _ ↦ f)) :
    ∀ᶠ x : ℝ in atTop, ∀ z : ℂ, |z.im| ≤ V → z.re = x → f z = 0 := by
  obtain ⟨m,hm⟩ := S.interior hv hV
  filter_upwards [eventual_shift (eventual_uniform hc) (-(m:ℝ))] with x hx z hz he
  rw [← sub_eq_add_neg] at hx
  let A := (S.F z).re - S.N (x-m)
  have hp : 0 < A := (Real.exp_pos _).trans_le (show S.N (x-m) ≤ A by
    dsimp [A]; rw [← he]; exact hm z hz)
  have hb (K : ℝ) (hk : 0 < K) : ‖f z‖ ≤ 2*Real.exp (-A*K) := by
    have h := S.slab.weighted_bound hk (show 0 ≤ S.N (x-m) from Real.exp_nonneg _)
      hx (by intro n; rw [mul_zero]; positivity) hf (z := z) (hz.trans_lt hV) m
      (by simp [he])
    rwa [show -A*K = -K*((S.F z).re - S.N (x-m)) by dsimp [A]; ring]
  have ht := (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hp))).const_mul 2
  rw [mul_zero] at ht
  exact norm_eq_zero.mp (le_antisymm (ge_of_tendsto ht ((eventually_gt_atTop 0).mono hb))
    (norm_nonneg _))

end Strip
end Dulac.Recovery
