module

public import Dulac.Trajectory
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Transversality of tails near elementary vertices

In diagonal coordinates both oblique components of the velocity
eventually avoid zero. Indeed, at a diagonal direction the derivative
of the difference of their squared axial components has a prescribed
sign. Each oblique component of the position must then approach the
equilibrium strictly monotonically, so the squared distance also has
strictly negative derivative along every incoming tail. The proof
includes a zero eigenvalue and does not use a centre manifold.
-/

namespace Dulac.Vertex

open Set Filter
open scoped Topology

/-- Late simple zeros crossed in only one direction cannot recur. -/
private theorem eventually_no_zero {f v : ℝ → ℝ}
    (h : ∀ᶠ t in atTop, HasDerivAt f (v t) t ∧ (f t = 0 → v t < 0)) :
    ∀ᶠ t in atTop, f t ≠ 0 := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp h
  by_cases he : ∃ b ≥ a, f b = 0
  · obtain ⟨b, hb, hb'⟩ := he
    have hle (c : ℝ) (hc : b ≤ c) : f c ≤ 0 := by
      exact image_le_of_deriv_right_lt_deriv_boundary
        (a := b) (b := c) (f' := v) (B := fun _ => 0) (B' := fun _ => 0)
        (fun t ht => (ha t (hb.trans ht.1)).1.continuousAt.continuousWithinAt)
        (fun t ht => (ha t (hb.trans ht.1)).1.hasDerivWithinAt) hb'.le
        (fun t => hasDerivAt_const t _) (fun t ht => (ha t (hb.trans ht.1)).2)
        (right_mem_Icc.mpr hc)
    filter_upwards [eventually_gt_atTop b] with t ht hzero
    have hm : IsLocalMax f t := eventually_of_mem (Ioi_mem_nhds ht)
      fun s hs => (hle s hs.le).trans hzero.ge
    obtain ⟨hd, hn⟩ := ha t (hb.trans ht.le)
    exact (hn hzero).ne (hm.hasDerivAt_eq_zero hd)
  · filter_upwards [eventually_ge_atTop a] with t ht heq
    exact he ⟨t, ht, heq⟩

/-- If a convergent function has no stationary point on a tail,
a positive derivative points towards its limiting value. -/
private theorem below_limit {f v : ℝ → ℝ} {a t : ℝ} (ht : Tendsto f atTop (𝓝 a))
    (hd : ∀ s ≥ t, HasDerivAt f (v s) s ∧ v s ≠ 0) (hp : 0 < v t) : f t < a := by
  by_contra! hn
  have hs := (hd t le_rfl).1.tendsto_slope.eventually_const_lt hp
  have he : ∀ᶠ s in 𝓝[>] t, t < s ∧ f t < f s := by
    filter_upwards [self_mem_nhdsWithin, (eventually_nhdsWithin_iff.mp hs).filter_mono
      nhdsWithin_le_nhds] with s hts hs'
    exact ⟨hts, (slope_pos_iff_of_le hts.le).mp (hs' hts.ne')⟩
  obtain ⟨s, hts, hs'⟩ := he.exists
  obtain ⟨u, hsu, hu⟩ := ((eventually_gt_atTop s).and (ht.eventually_lt_const
    (hn.trans_lt hs'))).exists
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (hts.trans hsu).le)
    (show ContinuousOn f (Icc t u) from fun z hz => (hd z hz.1).1.continuousAt.continuousWithinAt)
  have hm' : m ∈ Ioo t u := by
    have hle : f s ≤ f m := hmax ⟨hts.le, hsu.le⟩
    exact ⟨hm.1.lt_of_ne (fun h => (hs'.trans_le hle).ne (congrArg f h)),
      hm.2.lt_of_ne (fun h => (hu.trans_le hle).ne' (congrArg f h))⟩
  have hloc : IsLocalMax f m := eventually_of_mem (Icc_mem_nhds hm'.1 hm'.2) fun _ hz => hmax hz
  exact (hd m hm.1).2 (hloc.hasDerivAt_eq_zero (hd m hm.1).1)

private theorem points_towards_limit {f v : ℝ → ℝ} {a : ℝ} (ht : Tendsto f atTop (𝓝 a))
    (hd : ∀ᶠ t in atTop, HasDerivAt f (v t) t ∧ v t ≠ 0) :
    ∀ᶠ t in atTop, (f t - a) * v t < 0 := by
  obtain ⟨b, hb⟩ := eventually_atTop.mp hd
  filter_upwards [eventually_ge_atTop b] with t ht'
  have h (s) (hs : t ≤ s) := hb s (ht'.trans hs)
  rcases (h t le_rfl).2.lt_or_gt with hn | hp
  · have he := below_limit ht.neg (fun s hs => ⟨(h s hs).1.neg, neg_ne_zero.mpr (h s hs).2⟩)
      (neg_pos.mpr hn)
    exact mul_neg_of_pos_of_neg (sub_pos.mpr (neg_lt_neg_iff.mp he)) hn
  · exact mul_neg_of_neg_of_pos (sub_neg.mpr (below_limit ht h hp)) hp

variable {X : Plane → Plane} {γ : ℝ → Plane} {p : Plane} {a b : ℝ}

private theorem sign_on_diagonals (hX : ContDiffAt ℝ 1 X p)
    (hD : ∀ v, fderiv ℝ X p v = (a * v.1, b * v.2)) (hab : a ≠ b) :
    ∀ᶠ q in 𝓝 p, ∀ v : Plane, v ≠ 0 → v.1^2 = v.2^2 →
      0 < (a-b) * (v.1 * (fderiv ℝ X q v).1 - v.2 * (fderiv ℝ X q v).2) := by
  let d (q : Plane) (v : Plane) := (a-b) * (v.1 * (fderiv ℝ X q v).1 - v.2 * (fderiv ℝ X q v).2)
  have hsmul (q v : Plane) (r : ℝ) : d q (r • v) = r^2 * d q v := by
    simp [d, map_smul]
    ring
  have hside (r : ℝ) (hr : r^2 = 1) : ∀ᶠ q in 𝓝 p, 0 < d q (1,r) := by
    have hc : ContinuousAt (fun q => fderiv ℝ X q (1,r)) p :=
      (hX.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
    have hd : ContinuousAt (fun q => d q (1,r)) p :=
      continuousAt_const.mul ((continuousAt_const.mul hc.fst).sub (continuousAt_const.mul hc.snd))
    have he : d p (1,r) = (a-b)^2 := by
      unfold d
      rw [hD]
      change (a-b) * (1 * (a * 1) - r * (b * r)) = (a-b)^2
      rw [show r * (b*r) = b * r^2 by ring, hr]
      ring
    exact hd (Ioi_mem_nhds (show 0 < d p (1,r) from he.symm ▸ sq_pos_of_ne_zero (sub_ne_zero.mpr hab)))
  filter_upwards [hside 1 (by norm_num), hside (-1) (by norm_num)] with q hpos hneg v hn he
  have hv : v.1 ≠ 0 := by
    intro hz
    exact hn (Prod.ext hz (sq_eq_zero_iff.mp (by simpa [hz] using he.symm)))
  change 0 < d q v
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he.symm with hp | hp
  · rw [show v = v.1 • (1,1) by simp [Prod.ext_iff, hp], hsmul]
    exact mul_pos (sq_pos_of_ne_zero hv) hpos
  · rw [show v = v.1 • (1,-1) by simp [Prod.ext_iff, hp], hsmul]
    exact mul_pos (sq_pos_of_ne_zero hv) hneg

theorem eventually_avoids_diagonals (hX : ContDiffAt ℝ 1 X p)
    (hD : ∀ v, fderiv ℝ X p v = (a * v.1, b * v.2)) (hab : a ≠ b)
    (ht : Tendsto γ atTop (𝓝 p))
    (hd : ∀ᶠ t in atTop, HasDerivAt γ (X (γ t)) t ∧ X (γ t) ≠ 0) :
    ∀ᶠ t in atTop, (X (γ t)).1^2 ≠ (X (γ t)).2^2 := by
  let v := X ∘ γ
  let w := fun t => fderiv ℝ X (γ t) (v t)
  let f := fun t => (a-b) * ((v t).2^2 - (v t).1^2)
  let z := fun t => -2 * ((a-b) * ((v t).1 * (w t).1 - (v t).2 * (w t).2))
  have he : ∀ᶠ t in atTop, HasDerivAt f (z t) t ∧ (f t = 0 → z t < 0) := by
    filter_upwards [hd, ht.eventually (hX.eventually (by simp)),
      ht.eventually (sign_on_diagonals hX hD hab)] with t hγ hreg hsign
    have hv : HasDerivAt v (w t) t :=
      (hreg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hγ.1
    have hx : HasDerivAt (fun t => (v t).1) (w t).1 t := by simpa using hv.hasFDerivAt.fst.hasDerivAt
    have hy : HasDerivAt (fun t => (v t).2) (w t).2 t := by simpa using hv.hasFDerivAt.snd.hasDerivAt
    constructor
    · exact (((hy.pow 2).sub (hx.pow 2)).const_mul (a-b)).congr_deriv (by simp [z]; ring)
    intro hz
    have hdiag := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hab))
    exact mul_neg_of_neg_of_pos (by norm_num) (hsign _ hγ.2 hdiag.symm)
  filter_upwards [eventually_no_zero he] with t hf heq
  exact hf (by simp [f, v, heq])

/-- Squared Euclidean distance in the planar chart. -/
def radius (p q : Plane) := (q.1 - p.1)^2 + (q.2 - p.2)^2

def radial (p q v : Plane) := 2 * ((q.1 - p.1) * v.1 + (q.2 - p.2) * v.2)

theorem radius_deriv {v : Plane} {t : ℝ} (h : HasDerivAt γ v t) :
    HasDerivAt (fun s => radius p (γ s)) (radial p (γ t) v) t := by
  have hx : HasDerivAt (fun t => (γ t).1) v.1 t := by simpa using h.hasFDerivAt.fst.hasDerivAt
  have hy : HasDerivAt (fun t => (γ t).2) v.2 t := by simpa using h.hasFDerivAt.snd.hasDerivAt
  exact (((hx.sub_const p.1).pow 2).add ((hy.sub_const p.2).pow 2)).congr_deriv
    (by simp [radial]; ring)

theorem radial_neg (hX : ContDiffAt ℝ 1 X p)
    (hD : ∀ v, fderiv ℝ X p v = (a * v.1, b * v.2)) (hab : a ≠ b)
    (ht : Tendsto γ atTop (𝓝 p))
    (hd : ∀ᶠ t in atTop, HasDerivAt γ (X (γ t)) t ∧ X (γ t) ≠ 0) :
    ∀ᶠ t in atTop, radial p (γ t) (X (γ t)) < 0 := by
  let v := X ∘ γ
  have hne := eventually_avoids_diagonals hX hD hab ht hd
  have hdir (s : ℝ) (hs : s^2 = 1) :
      ∀ᶠ t in atTop, ((γ t).1 + s * (γ t).2 - (p.1 + s*p.2)) *
        ((v t).1 + s * (v t).2) < 0 := by
    apply points_towards_limit (ht.fst_nhds.add (ht.snd_nhds.const_mul s))
    filter_upwards [hd, hne] with t ht' hn
    have hx : HasDerivAt (fun t => (γ t).1) (v t).1 t := by
      simpa [v] using ht'.1.hasFDerivAt.fst.hasDerivAt
    have hy : HasDerivAt (fun t => (γ t).2) (v t).2 t := by
      simpa [v] using ht'.1.hasFDerivAt.snd.hasDerivAt
    refine ⟨hx.add (hy.const_mul s), fun he => hn ?_⟩
    change (v t).1 ^ 2 = (v t).2 ^ 2
    rw [eq_neg_of_add_eq_zero_left he, neg_sq, mul_pow, hs, one_mul]
  filter_upwards [hdir 1 (by norm_num), hdir (-1) (by norm_num)] with t h₁ h₂
  change 2 * (((γ t).1-p.1) * (v t).1 + ((γ t).2-p.2) * (v t).2) < 0
  linarith

theorem radial_pos (hX : ContDiffAt ℝ 1 X p)
    (hD : ∀ v, fderiv ℝ X p v = (a * v.1, b * v.2)) (hab : a ≠ b)
    (ht : Tendsto γ atBot (𝓝 p))
    (hd : ∀ᶠ t in atBot, HasDerivAt γ (X (γ t)) t ∧ X (γ t) ≠ 0) :
    ∀ᶠ t in atBot, 0 < radial p (γ t) (X (γ t)) := by
  have hD' (v : Plane) : fderiv ℝ (-X) p v = (-a * v.1, -b * v.2) := by
    simp [fderiv_neg, hD]
  have hd' : ∀ᶠ t in atTop, HasDerivAt (γ ∘ Neg.neg) ((-X) (γ (-t))) t ∧ (-X) (γ (-t)) ≠ 0 := by
    filter_upwards [tendsto_neg_atTop_atBot.eventually hd] with t ht'
    exact ⟨by simpa using ht'.1.scomp t (hasDerivAt_neg t), neg_ne_zero.mpr ht'.2⟩
  have h := radial_neg (X := -X) hX.neg hD' (neg_injective.ne hab)
    (ht.comp tendsto_neg_atTop_atBot) hd'
  filter_upwards [tendsto_neg_atBot_atTop.eventually h] with t ht'
  simp [radial] at ht' ⊢
  linarith

end Dulac.Vertex
