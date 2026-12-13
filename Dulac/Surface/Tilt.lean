module

public import Dulac.Surface.LocalDirection
public import Dulac.Resolution.Charts

@[expose] public section

/-! # Parametrizing a neighbourhood of an exceptional direction -/

namespace Dulac.Surface

open Filter Set Function Resolution
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {D : Set E} {p : E} {B : Patch D p}

noncomputable section

def tip (a : ℝ) (u : Plane) : Plane := (1,u.2+a)

theorem down_tip (a : ℝ) (u : Plane) : down a u = u.1 • tip a u := by
  simp [down, tip]

@[simp] theorem down_zero (a : ℝ) : down a 0 = 0 := by simp [down]

theorem tip_an (a : ℝ) (u : Plane) : AnalyticAt ℝ (tip a) u :=
  analyticAt_const.prod (analyticAt_snd.add analyticAt_const)

theorem down_an (a : ℝ) (u : Plane) : AnalyticAt ℝ (down a) u :=
  analyticAt_fst.prod (analyticAt_fst.mul (analyticAt_snd.add analyticAt_const))

theorem down_lim (a : ℝ) : Tendsto (down a) (𝓝 0) (𝓝 0) := by
  simpa using (down_an a 0).continuousAt.tendsto

/-- A signed chart retains the sign of the first coordinate off the
exceptional fibre. The second new coordinate is the slope minus a. -/
structure Tilt (G : Frame B) (S : Energy E) (v : E) (a : ℝ) where
  mem : (p,v) ∈ closure (S.lifted D p)
  e : ℝ
  sq : e^2 = 1
  pos : 0 < e * (G.dir (p,v)).1
  slope : (G.dir (p,v)).2 = (G.dir (p,v)).1 * a

namespace Tilt

variable {G : Frame B} {S : Energy E} {v : E} {a : ℝ} (H : Tilt G S v a)

omit [CompleteSpace E] in
theorem exists_of_ne (hv : (p,v) ∈ closure (S.lifted D p)) (hn : (G.dir (p,v)).1 ≠ 0) :
    Nonempty (Tilt G S v ((G.dir (p,v)).2 / (G.dir (p,v)).1)) := by
  have hs : (G.dir (p,v)).2 = (G.dir (p,v)).1 * ((G.dir (p,v)).2 / (G.dir (p,v)).1) := by
    field_simp
  rcases lt_or_gt_of_ne hn with h | h
  · exact ⟨⟨hv,-1,by norm_num,by simpa,hs⟩⟩
  · exact ⟨⟨hv,1,by norm_num,by simpa,hs⟩⟩

omit [CompleteSpace E] in
theorem en : H.e ≠ 0 := left_ne_zero_of_mul H.pos.ne'

omit [CompleteSpace E] in
theorem dn (H : Tilt G S v a) : (G.dir (p,v)).1 ≠ 0 := right_ne_zero_of_mul H.pos.ne'

omit [CompleteSpace E] in
theorem abs_eq {t : ℝ} (ht : 0 < H.e * t) : |t| = H.e * t := by
  have he := H.sq
  rcases sq_eq_one_iff.mp he with h | h
  · rw [h, one_mul] at ht ⊢
    exact abs_of_pos ht
  · rw [h, neg_one_mul] at ht ⊢
    exact abs_of_neg (neg_pos.mp ht)

def coord (_H : Tilt G S v a) (y : E × E) : Plane :=
  ((B.coord y.1).1, (G.dir y).2 / (G.dir y).1 - a)

def tangent (_H : Tilt G S v a) (u : Plane) : E := G.l (down a u) (tip a u)

def factor (u : Plane) := H.e / S.len (H.tangent u)

def lift (u : Plane) : E × E := (B.lift (down a u), H.factor u • H.tangent u)

omit [CompleteSpace E] in
theorem c0 : H.coord (p,v) = 0 := by simp [coord, B.c0, H.slope, H.dn]

omit [CompleteSpace E] in
theorem ac : AnalyticAt ℝ H.coord (p,v) :=
  (analyticAt_fst.comp (B.ac.comp_of_eq analyticAt_fst rfl)).prod
    (((analyticAt_snd.comp (G.dir_an v)).div (analyticAt_fst.comp (G.dir_an v)) H.dn).sub
      analyticAt_const)

omit [CompleteSpace E] in
theorem atangent : AnalyticAt ℝ H.tangent 0 :=
  analytic_apply (G.al.comp_of_eq (down_an a 0) (down_zero a)) (tip_an a 0)

theorem tangent_ne : H.tangent 0 ≠ 0 := by
  intro h
  simp only [tangent, down_zero] at h
  have he := G.inverse (tip a 0)
  rw [h, map_zero] at he
  simpa [tip] using congrArg Prod.fst he

theorem af : AnalyticAt ℝ H.factor 0 :=
  analyticAt_const.div ((S.len_an H.tangent_ne).comp H.atangent) (S.len_pos H.tangent_ne).ne'

theorem fn : H.factor 0 ≠ 0 := div_ne_zero H.en (S.len_pos H.tangent_ne).ne'

theorem al : AnalyticAt ℝ H.lift 0 :=
  (B.al.comp_of_eq (down_an a 0) (down_zero a)).prod (H.af.smul H.atangent)

omit [CompleteSpace E] in
theorem ray {y : E × E} (hn : (G.dir y).1 ≠ 0) :
    G.dir y = (G.dir y).1 • tip a (H.coord y) := by
  apply Prod.ext
  · simp [tip]
  · simp only [tip, coord, Prod.smul_snd, smul_eq_mul, sub_add_cancel]
    field_simp

omit [CompleteSpace E] in
theorem recover {u : Plane} {t : ℝ} {w : E}
    (he : w = t • H.tangent u) (hv : S.val w = 1) (ht : 0 < H.e * t) :
    H.factor u = t := by
  have hlen : S.len w = 1 := by simp [Energy.len, hv]
  rw [he, S.len_scale, H.abs_eq ht] at hlen
  have hn : S.len (H.tangent u) ≠ 0 := by intro hh; simp [hh] at hlen
  apply (div_eq_iff hn).mpr
  calc
    H.e = H.e * (H.e * t * S.len (H.tangent u)) := by rw [hlen, mul_one]
    _ = H.e^2 * (t * S.len (H.tangent u)) := by ring
    _ = _ := by rw [H.sq, one_mul]

theorem l0 : H.lift 0 = (p,v) := by
  have he := (G.exceptional S H.mem).1
  rw [H.ray H.dn, H.c0, map_smul] at he
  have hv : v = (G.dir (p,v)).1 • H.tangent 0 := by simpa [tangent] using he.symm
  rw [lift, down_zero, B.l0, H.recover hv (S.val_one H.mem) H.pos, ← hv]

omit [CompleteSpace E] in
theorem base :
    ∀ᶠ y in 𝓝 (p,v), y ∈ closure (S.lifted D p) →
      0 < H.e * (G.dir y).1 ∧ down a (H.coord y) = B.coord y.1 := by
  have hc : ContinuousAt (fun y => H.e * (G.dir y).1) (p,v) :=
    continuousAt_const.mul (G.dir_an v).continuousAt.fst
  filter_upwards [hc (Ioi_mem_nhds H.pos), G.plane_ray S v] with y hy hr hm
  refine ⟨hy,?_⟩
  have h1 : (H.coord y).1 = S.len (y.1 - p) * (G.dir y).1 := congrArg Prod.fst (hr hm)
  rw [down_tip, h1, mul_smul, ← H.ray (right_ne_zero_of_mul hy.ne'), ← hr hm]

theorem lc : ∀ᶠ y in 𝓝 (p,v), y ∈ closure (S.lifted D p) → H.lift (H.coord y) = y := by
  filter_upwards [H.base, G.ambient_ray S v, (continuous_fst.tendsto (p,v)).eventually B.lc]
    with y hb ha hl hm
  obtain ⟨he,hd⟩ := hb hm
  have hv := ha hm
  rw [← hd, H.ray (right_ne_zero_of_mul he.ne'), map_smul] at hv
  have hh : y.2 = (G.dir y).1 • H.tangent (H.coord y) := hv.symm
  exact Prod.ext (by simp [lift, hd, hl (S.proj_mem hm)])
    (by simp only [lift, H.recover hh (S.val_one hm) he, ← hh])

end Tilt
end
end Dulac.Surface
