module

public import Dulac.SaddleNode.Passage
public import Dulac.Dynamics.Passage

@[expose] public section

/-! # Real level curves of a complex first integral in a rectangle -/

open Filter Set Function Dulac.Saddle Dulac.Saddle.Axis
open scoped Topology ContDiff

noncomputable section
namespace Dulac.SaddleNode

variable {F : Point → Point} {l : ℝ}

/-- The real part is a regular coordinate in each fiber. -/
structure Integral (F : Point → Point) (r s : ℝ) where
  J : Point → ℂ
  analytic : ∀ p ∈ region r s, AnalyticAt ℝ J p
  inv : ∀ p ∈ region r s, fderiv ℝ J p (F p) = 0
  vp : ∀ p ∈ region r s, 0 < (fderiv ℝ J p (0,1)).re
  fp : ∀ p ∈ region r s, 0 < (F p).1

namespace Integral

variable {r s x y z : ℝ} (L : Integral F r s)

def I (p : Point) := (L.J p).re

lemma real_analytic {p : Point} (hp : p ∈ region r s) : AnalyticAt ℝ L.I p :=
  (Complex.reCLM.analyticAt _).comp (L.analytic p hp)

lemma diff {p : Point} (hp : p ∈ region r s) (v : Point) :
    fderiv ℝ L.I p v = (fderiv ℝ L.J p v).re := by
  have he := (Complex.reCLM.hasFDerivAt.comp p (L.analytic p hp).differentiableAt.hasFDerivAt).fderiv
  exact congrArg (fun A : Point →L[ℝ] ℝ => A v) he

lemma ri {p : Point} (hp : p ∈ region r s) : fderiv ℝ L.I p (F p) = 0 := by
  rw [L.diff hp,L.inv p hp,Complex.zero_re]

lemma rd (hx : x ∈ Ioo 0 r) (hy : y ∈ Ioo (-s) s) :
    HasDerivAt (fun y => L.I (x,y)) (fderiv ℝ L.I (x,y) (0,1)) y :=
  (L.real_analytic (p := (x,y)) ⟨hx,hy⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))

lemma mono (hx : x ∈ Ioo 0 r) : StrictMonoOn (fun y => L.I (x,y)) (Ioo (-s) s) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun _ hy => (L.rd hx hy).continuousAt.continuousWithinAt)
  intro y hy
  rw [isOpen_Ioo.interior_eq] at hy
  rw [(L.rd hx hy).deriv,L.diff ⟨hx,hy⟩]
  exact L.vp _ ⟨hx,hy⟩

def atLevel (z x : ℝ) := Classical.epsilon (fun y => y ∈ Ioo (-s) s ∧ L.I (x,y) = z)

lemma level_eq (hx : x ∈ Ioo 0 r) (hy : y ∈ Ioo (-s) s) (he : L.I (x,y) = z) :
    L.atLevel z x = y := by
  have hr := Classical.epsilon_spec (p := fun y => y ∈ Ioo (-s) s ∧ L.I (x,y) = z) ⟨y,hy,he⟩
  exact (L.mono hx).injOn hr.1 hy (hr.2.trans he.symm)

lemma level_analytic (hx : x ∈ Ioo 0 r) (hy : y ∈ Ioo (-s) s) (he : L.I (x,y) = z) :
    AnalyticAt ℝ (L.atLevel z) x ∧ ∀ᶠ u in 𝓝 x, L.I (u,L.atLevel z u) = z := by
  have hn : deriv (fun y => L.I (x,y)) y ≠ 0 := by
    rw [(L.rd hx hy).deriv,L.diff ⟨hx,hy⟩]
    exact (L.vp _ ⟨hx,hy⟩).ne'
  obtain ⟨g,hg,ha,he',_⟩ := analytic_event (L.real_analytic (p := (x,y)) ⟨hx,hy⟩) hn
  have hg' : Tendsto g (𝓝 x) (𝓝 y) := hg ▸ ha.continuousAt.tendsto
  have h : g =ᶠ[𝓝 x] L.atLevel z := by
    filter_upwards [isOpen_Ioo.mem_nhds hx,hg' (isOpen_Ioo.mem_nhds hy),he'] with t ht hy he'
    exact (L.level_eq ht hy (he'.trans he)).symm
  exact ⟨ha.congr h,(h.and he').mono fun _ hh => by rw [←hh.1,hh.2,he]⟩

/-- The real level curve is tangent to the real field, so the *whole*
lateral first integral is constant on it. -/
lemma level_deriv (hx : x ∈ Ioo 0 r) (hy : y ∈ Ioo (-s) s) (he : L.I (x,y) = z) :
    HasDerivAt (fun t => L.J (t,L.atLevel z t)) 0 x := by
  have e := L.level_eq hx hy he
  let p := (x,L.atLevel z x)
  have hp : p ∈ region r s := ⟨hx,by simpa [p,e]⟩
  obtain ⟨ha,hh⟩ := L.level_analytic hx hy he
  let v := ((1:ℝ),deriv (L.atLevel z) x)
  have hd : HasDerivAt (fun t => (t,L.atLevel z t)) v x :=
    (hasDerivAt_id x).prodMk ha.differentiableAt.hasDerivAt
  have hi := (L.real_analytic hp).differentiableAt.hasFDerivAt.comp_hasDerivAt
    (f := fun t => (t,L.atLevel z t)) x hd
  have hz : fderiv ℝ L.I p v = 0 := hi.unique ((hasDerivAt_const x z).congr_of_eventuallyEq hh)
  have hfp := (L.fp p hp).ne'
  have hsub : v - (F p).1⁻¹ • F p = (v.2 - (F p).1⁻¹ * (F p).2) • ((0,1):Point) := by
    ext <;> simp [v,hfp]
  have hv : v = (F p).1⁻¹ • F p := by
    have h := congrArg (fderiv ℝ L.I p) hsub
    rw [map_sub,map_smul,map_smul,hz,L.ri hp,smul_zero,sub_zero,smul_eq_mul,L.diff hp] at h
    have he := (mul_eq_zero.mp h.symm).resolve_right (L.vp p hp).ne'
    rw [he,zero_smul] at hsub
    exact sub_eq_zero.mp hsub
  have hj := (L.analytic p hp).differentiableAt.hasFDerivAt.comp_hasDerivAt
    (f := fun t => (t,L.atLevel z t)) x hd
  rw [hv,map_smul,L.inv p hp,smul_zero] at hj
  exact hj

lemma matching {a b c d : ℝ} (ha : a ∈ Ioo 0 r) (hb : b ∈ Ioo 0 r) (hab : a < b)
    (hc : c ∈ Ioo (-s) s) (hd : d ∈ Ioo (-s) s) (he : L.I (a,c) = L.I (b,d))
    (H : ∀ t ∈ Icc a b, ∃ y ∈ Ioo (-s) s, L.I (t,y) = L.I (a,c)) :
    L.J (a,c) = L.J (b,d) := by
  let g := fun t => L.J (t,L.atLevel (L.I (a,c)) t)
  have hh (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt g 0 t := by
    obtain ⟨y,hy,he⟩ := H t ht
    exact L.level_deriv ⟨ha.1.trans_le ht.1,ht.2.trans_lt hb.2⟩ hy he
  have he' : g a = g b := (convex_Icc a b).is_const_of_fderivWithin_eq_zero
    (𝕜 := ℝ) (fun t ht => (hh t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hh t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hab t ht)]
      simp)
    ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩
  simpa only [g,L.level_eq ha hc rfl,L.level_eq hb hd he.symm] using he'

lemma horizontal {p : Point} (hp : p ∈ region r s) (hn : (F p).2 < 0) :
    0 < deriv (fun t => L.I (t,p.2)) p.1 := by
  have hd : HasDerivAt (fun t => L.I (t,p.2)) (fderiv ℝ L.I p (1,0)) p.1 :=
    (L.real_analytic hp).differentiableAt.hasFDerivAt.comp_hasDerivAt
      (f := fun t => (t,p.2)) p.1 ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
  have he : F p = (F p).1 • ((1,0):Point) + (F p).2 • ((0,1):Point) := by ext <;> simp
  have h := L.ri hp
  rw [he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,L.diff hp (0,1)] at h
  have hn := mul_neg_of_neg_of_pos hn (L.vp p hp)
  rw [hd.deriv]
  exact pos_of_mul_pos_right (by linarith : 0 < (F p).1 * fderiv ℝ L.I p (1,0)) (L.fp p hp).le

end Integral
end Dulac.SaddleNode
