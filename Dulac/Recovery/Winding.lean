module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Winding cores

We use the logarithmic coordinate `T = -Log s` of Definition 3.1.
The logarithmic inequality is convenient for the maximum principle.
-/

noncomputable section

open Set

namespace Dulac.Recovery

/-- Parameters of a winding core. -/
structure Core where
  L : ℝ
  κ : ℝ
  pos : 0 < κ
  lt : κ < L

namespace Core

variable (d : Core)

lemma Lpos : 0 < d.L := d.pos.trans d.lt

/-- Minus the logarithm of the ratio in (3.1). -/
def gain (T : ℂ) : ℝ :=
  T.re - d.L - d.κ * (Real.log ‖T‖ - Real.log d.L)

/-- The right component of (3.1), in the logarithmic plane. -/
def domain : Set ℂ := {T | d.L < T.re ∧ 0 < d.gain T}

theorem mem_domain_iff (T : ℂ) :
    T ∈ d.domain ↔ d.L < T.re ∧
      Real.exp (-T.re) * ‖T‖ ^ d.κ < Real.exp (-d.L) * d.L ^ d.κ := by
  change _ ∧ _ ↔ _ ∧ _
  by_cases h : d.L < T.re
  · have hp : 0 < ‖T‖ := (d.Lpos.trans h).trans_le (Complex.re_le_norm _)
    simp only [h, true_and, Real.rpow_def_of_pos hp, Real.rpow_def_of_pos d.Lpos,
      ← Real.exp_add, Real.exp_lt_exp, gain]
    constructor <;> intro h' <;> linarith
  · simp only [h, false_and]

theorem isOpen_domain : IsOpen d.domain := by
  rw [show d.domain = {T : ℂ | d.L < T.re} ∩
      {T | Real.exp (-T.re) * ‖T‖ ^ d.κ < Real.exp (-d.L) * d.L ^ d.κ} by
    ext T
    exact d.mem_domain_iff T]
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt (Complex.continuous_re.neg.rexp.mul
      ((Real.continuous_rpow_const d.pos.le).comp continuous_norm)) continuous_const)

lemma closure_re {T : ℂ} (h : T ∈ closure d.domain) : d.L ≤ T.re :=
  closure_minimal (fun _ hx ↦ hx.1.le)
    (isClosed_le continuous_const Complex.continuous_re) h

lemma gain_le {T : ℂ} (h : d.L ≤ T.re) : d.gain T ≤ T.re - d.L :=
  sub_le_self _ (mul_nonneg d.pos.le (sub_nonneg.mpr
    (Real.log_le_log d.Lpos (h.trans (Complex.re_le_norm _)))))

lemma gain_nonpos_of_not_mem {T : ℂ} (h : d.L ≤ T.re) (hn : T ∉ d.domain) :
    d.gain T ≤ 0 := by
  by_contra! hp
  exact hn ⟨sub_pos.mp (hp.trans_le (d.gain_le h)), hp⟩

/-- Estimate (3.2), with an arbitrary nonnegative real power. -/
theorem power_bound {T : ℂ} (h : T ∈ d.domain) {m α : ℝ}
    (hα : 0 ≤ α) (hm : m ≤ d.κ * α) :
    Real.exp (-α * T.re) * ‖T‖ ^ m ≤ Real.exp (-α * d.L) * d.L ^ m := by
  have ht := h.1.le.trans (Complex.re_le_norm _)
  have hl := sub_nonneg.mpr (Real.log_le_log d.Lpos ht)
  rw [Real.rpow_def_of_pos (d.Lpos.trans_le ht), Real.rpow_def_of_pos d.Lpos,
    ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hp := mul_nonneg hα h.2.le
  unfold gain at hp
  linarith [mul_le_mul_of_nonneg_right hm hl]

lemma log_increment {x : ℝ} (hx : d.L < x) :
    d.κ * (Real.log x - Real.log d.L) < x - d.L := by
  have hpos : 0 < x := d.Lpos.trans hx
  have hd : d.L ≠ 0 := d.Lpos.ne'
  have he := Real.log_le_sub_one_of_pos (div_pos hpos d.Lpos)
  rw [Real.log_div hpos.ne' hd, ← div_self hd, ← sub_div] at he
  have hlog : 0 < Real.log x - Real.log d.L :=
    sub_pos.mpr (Real.log_lt_log d.Lpos hx)
  calc
    _ < d.L * (Real.log x - Real.log d.L) := mul_lt_mul_of_pos_right d.lt hlog
    _ ≤ x - d.L := by simpa only [mul_comm] using (le_div_iff₀ d.Lpos).mp he

lemma real_mem {x : ℝ} (hx : d.L < x) : (x : ℂ) ∈ d.domain := by
  refine ⟨hx, ?_⟩
  simpa [gain, Real.norm_of_nonneg (d.Lpos.trans hx).le] using d.log_increment hx

lemma gain_mono {d' : Core} (hL : d.L ≤ d'.L) (hk : d.κ ≤ d'.κ)
    {T : ℂ} (h : d'.L ≤ T.re) : d'.gain T ≤ d.gain T := by
  have hb : d.κ * (Real.log d'.L - Real.log d.L) ≤ d'.L - d.L := by
    rcases hL.eq_or_lt with he | he
    · simp [he]
    · exact (d.log_increment he).le
  have ha := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr
    (Real.log_le_log d'.Lpos (h.trans (Complex.re_le_norm _))))
  unfold gain
  linarith

theorem nested {d' : Core} (hL : d.L ≤ d'.L) (hk : d.κ ≤ d'.κ) :
    d'.domain ⊆ d.domain :=
  fun _ h ↦ ⟨hL.trans_lt h.1, h.2.trans_le (d.gain_mono hL hk h.1.le)⟩

end Core
end Dulac.Recovery
