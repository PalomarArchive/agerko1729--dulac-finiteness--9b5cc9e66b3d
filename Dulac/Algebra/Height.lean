module

public import Dulac.Algebra.Domains

@[expose] public section

/-!
# Winding height (4.1)–(4.3), (4.8)

Outside the right winding region the height is assigned a dummy value.
-/

noncomputable section

open Filter Topology

namespace Dulac.Algebra

def curve (κ u : ℝ) := u - κ * Real.log u

def level (κ : ℝ) (T : ℂ) := T.re - κ * Real.log ‖T‖

def rightRegion (κ : ℝ) : Set ℂ :=
  {T | κ < T.re ∧ curve κ κ < level κ T}

variable {κ : ℝ} {T : ℂ}

theorem curve_strictMonoOn (hk : 0 < κ) : StrictMonoOn (curve κ) (Set.Ici κ) := by
  intro x hx y hy h
  have hp := hk.trans_le hx
  have hq := hp.trans h
  have hl := Real.log_lt_sub_one_of_pos (div_pos hq hp) (div_ne_one_of_ne h.ne')
  rw [Real.log_div hq.ne' hp.ne', ← div_self hp.ne', ← sub_div, lt_div_iff₀ hp] at hl
  have he := mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr (Real.log_le_log hp h.le))
  unfold curve
  linarith

theorem level_le_curve_re (hk : 0 < κ) (ht : 0 < T.re) :
    level κ T ≤ curve κ T.re :=
  sub_le_sub_left (mul_le_mul_of_nonneg_left (Real.log_le_log ht (Complex.re_le_norm _)) hk.le) _

theorem continuousAt_level (ht : 0 < T.re) : ContinuousAt (level κ) T :=
  Complex.continuous_re.continuousAt.sub
    ((continuous_norm.continuousAt.log (ht.trans_le (Complex.re_le_norm _)).ne').const_mul κ)

theorem isOpen_rightRegion (hk : 0 < κ) : IsOpen (rightRegion κ) := by
  refine isOpen_iff_mem_nhds.mpr fun T hT => ?_
  exact ((Complex.continuous_re.continuousAt).eventually (lt_mem_nhds hT.1)).and
    ((continuousAt_level (hk.trans hT.1)).eventually (lt_mem_nhds hT.2))

theorem exists_height (hk : 0 < κ) (hT : T ∈ rightRegion κ) :
    ∃ u, κ < u ∧ u ≤ T.re ∧ curve κ u = level κ T := by
  have hc : ContinuousOn (curve κ) (Set.Icc κ T.re) := by
    intro x hx
    exact (continuousAt_id.sub ((Real.continuousAt_log (hk.trans_le hx.1).ne').const_mul κ)).continuousWithinAt
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc hT.1.le hc
    ⟨hT.2.le, level_le_curve_re hk (hk.trans hT.1)⟩
  refine ⟨u, lt_of_le_of_ne hu.1 ?_, hu.2, he⟩
  rintro rfl
  exact hT.2.ne he

def height (κ : ℝ) (T : ℂ) : ℝ := by
  classical
  exact if h : 0 < κ ∧ T ∈ rightRegion κ then (exists_height h.1 h.2).choose else 0

theorem height_spec (hk : 0 < κ) (hT : T ∈ rightRegion κ) :
    κ < height κ T ∧ height κ T ≤ T.re ∧ curve κ (height κ T) = level κ T := by
  rw [height, dite_eq_left ⟨hk, hT⟩]
  exact (exists_height hk hT).choose_spec

theorem height_unique (hk : 0 < κ) (hT : T ∈ rightRegion κ)
    {u : ℝ} (hu : κ ≤ u) (he : curve κ u = level κ T) : height κ T = u :=
  (curve_strictMonoOn hk).injOn (height_spec hk hT).1.le hu ((height_spec hk hT).2.2.trans he.symm)

theorem re_eq_height_add (hk : 0 < κ) (hT : T ∈ rightRegion κ) :
    T.re = height κ T + κ * Real.log (‖T‖ / height κ T) ∧ 1 ≤ ‖T‖ / height κ T := by
  obtain ⟨ha, hb, he⟩ := height_spec hk hT
  have hh := hk.trans ha
  have hl := hb.trans (Complex.re_le_norm T)
  refine ⟨?_, (one_le_div hh).mpr hl⟩
  rw [Real.log_div (hh.trans_le hl).ne' hh.ne']
  unfold curve level at he
  linarith

theorem continuousAt_height (hk : 0 < κ) (hT : T ∈ rightRegion κ) :
    ContinuousAt (height κ) T := by
  obtain ⟨ha, _, he⟩ := height_spec hk hT
  have hc := continuousAt_level (κ := κ) (hk.trans hT.1)
  have hd : ∀ᶠ z in 𝓝 T, z ∈ rightRegion κ := (isOpen_rightRegion hk).mem_nhds hT
  refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases le_total x κ with hl | hl
    · exact hd.mono fun _ hz => hl.trans_lt (height_spec hk hz).1
    · have hp := curve_strictMonoOn hk hl ha.le hx
      rw [he] at hp
      filter_upwards [hd, hc.eventually (lt_mem_nhds hp)] with z hz hl'
      obtain ⟨hb, _, he'⟩ := height_spec hk hz
      exact ((curve_strictMonoOn hk).lt_iff_lt hl hb.le).1 (he' ▸ hl')
  · have hl := ha.le.trans hx.le
    have hp := curve_strictMonoOn hk ha.le hl hx
    rw [he] at hp
    filter_upwards [hd, hc.eventually (gt_mem_nhds hp)] with z hz hl'
    obtain ⟨hb, _, he'⟩ := height_spec hk hz
    exact ((curve_strictMonoOn hk).lt_iff_lt hb.le hl).1 (he' ▸ hl')

theorem gain_eq_level_sub (p : Recovery.Core) (T : ℂ) :
    p.gain T = level p.κ T - curve p.κ p.L := by
  unfold Recovery.Core.gain level curve
  ring

theorem core_iff_height (p : Recovery.Core) (T : ℂ) :
    T ∈ p.domain ↔ T ∈ rightRegion p.κ ∧ p.L < height p.κ T := by
  constructor
  · rintro ⟨hL, hg⟩
    rw [gain_eq_level_sub, sub_pos] at hg
    have ht : T ∈ rightRegion p.κ :=
      ⟨p.lt.trans hL, (curve_strictMonoOn p.pos (Set.mem_Ici.mpr le_rfl) p.lt.le p.lt).trans hg⟩
    obtain ⟨hh, _, he⟩ := height_spec p.pos ht
    exact ⟨ht, ((curve_strictMonoOn p.pos).lt_iff_lt p.lt.le hh.le).1 (he ▸ hg)⟩
  · rintro ⟨ht, h⟩
    obtain ⟨hh, hb, he⟩ := height_spec p.pos ht
    refine ⟨h.trans_le hb, ?_⟩
    rw [gain_eq_level_sub, sub_pos, ← he]
    exact curve_strictMonoOn p.pos p.lt.le hh.le h

/-- Decreasing the winding parameter enlarges the right region and increases
the height. -/
theorem height_antitone (hk : 0 < κ) {κ' : ℝ} (hk' : κ ≤ κ') (ht : T ∈ rightRegion κ') :
    T ∈ rightRegion κ ∧ height κ' T ≤ height κ T := by
  obtain ⟨ha, hb, he⟩ := height_spec (hk.trans_le hk') ht
  have h := hk'.trans_lt ha
  have hd := sub_nonneg.mpr (Real.log_le_log (hk.trans h) (hb.trans (Complex.re_le_norm T)))
  have hl : curve κ (height κ' T) ≤ level κ T := by
    unfold curve level at he ⊢
    linarith [mul_nonneg (sub_nonneg.mpr hk') hd]
  have hu : T ∈ rightRegion κ :=
    ⟨h.trans_le hb, (curve_strictMonoOn hk (Set.mem_Ici.mpr le_rfl) h.le h).trans_le hl⟩
  obtain ⟨hh, _, he'⟩ := height_spec hk hu
  exact ⟨hu, ((curve_strictMonoOn hk).le_iff_le h.le hh.le).1 (he' ▸ hl)⟩

theorem height_smaller_im (hk : 0 < κ) {z w : ℂ} (hz : z ∈ rightRegion κ)
    (hr : w.re = z.re) (hi : |w.im| ≤ |z.im|) :
    w ∈ rightRegion κ ∧ height κ z ≤ height κ w := by
  have hL : κ < w.re := hr.symm ▸ hz.1
  have hl : level κ z ≤ level κ w := by
    have h := Real.log_le_log ((hk.trans hL).trans_le (Complex.re_le_norm w))
      (norm_le_of_smaller_im hr hi)
    rw [level, level, hr]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left h hk.le) _
  have hw : w ∈ rightRegion κ := ⟨hL, hz.2.trans_le hl⟩
  obtain ⟨ha, _, he⟩ := height_spec hk hz
  obtain ⟨hb, _, he'⟩ := height_spec hk hw
  exact ⟨hw, ((curve_strictMonoOn hk).le_iff_le ha.le hb.le).1 (by rwa [he, he'])⟩

end Dulac.Algebra
