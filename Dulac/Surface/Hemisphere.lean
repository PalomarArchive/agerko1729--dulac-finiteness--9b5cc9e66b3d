module

public import Dulac.Surface.Depth

@[expose] public section

/-! # Centred analytic charts of the two-sphere -/

namespace Dulac.Geometry

open Set Filter Function
open scoped Topology

noncomputable section

theorem closure_upper : closure upper ⊆ {v ∈ sphere | 0 ≤ v.2.2} := by
  refine closure_minimal ?_ ?_
  · exact fun _ h => ⟨h.1,h.2.le⟩
  exact (isCompact_sphere.isClosed.inter (isClosed_le continuous_const (continuous_snd.comp continuous_snd)))

theorem compact_upper : IsCompact (closure upper) :=
  isCompact_sphere.of_isClosed_subset isClosed_closure (fun _ h => (closure_upper h).1)

theorem Axis.analytic_turn (k : Axis) (u : Space) : AnalyticAt ℝ k.turn u := by
  cases k
  · exact (analyticAt_fst.comp analyticAt_snd).prod
      ((analyticAt_snd.comp analyticAt_snd).prod analyticAt_fst)
  · exact (analyticAt_snd.comp analyticAt_snd).prod (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))
  · exact analyticAt_id

theorem sign_sphere {e : ℝ} (he : e^2 = 1) {x : Space} (hx : x ∈ sphere) : e • x ∈ sphere := by
  change dot (e • x) (e • x) = 1
  have hh : dot (e • x) (e • x) = e^2 * dot x x := by simp [dot]; ring
  rw [hh,he,one_mul]
  exact hx

theorem sign_proj {e : ℝ} (he : e ≠ 0) (x : Space) : proj (e • x) = proj x := by
  simp [proj, mul_div_mul_left _ _ he]

structure Hemisphere (x : Space) where
  mem : x ∈ closure upper
  k : Axis
  e : ℝ
  sq : e ^ 2 = 1
  pos : 0 < e * (k.turn x).2.2

namespace Hemisphere

variable {x : Space} (H : Hemisphere x)

theorem exists_at (hx : x ∈ closure upper) : Nonempty (Hemisphere x) := by
  obtain ⟨k,hk⟩ := sphere_covered (closure_upper hx).1
  rcases lt_or_gt_of_ne hk with h | h
  · exact ⟨⟨hx,k,-1,by norm_num,by simpa⟩⟩
  · exact ⟨⟨hx,k,1,by norm_num,by simpa⟩⟩

theorem en : H.e ≠ 0 := left_ne_zero_of_mul H.pos.ne'

theorem zn : (H.k.turn x).2.2 ≠ 0 := right_ne_zero_of_mul H.pos.ne'

def b := proj (H.k.turn x)

def lift (u : Plane) := H.k.rev.turn (H.e • embed (u + H.b))

def coord (v : Space) := proj (H.k.turn v) - H.b

theorem ac : AnalyticAt ℝ H.coord x :=
  ((analytic_proj H.zn).comp (H.k.analytic_turn _)).sub analyticAt_const

theorem al (u : Plane) : AnalyticAt ℝ H.lift u := by
  have h : AnalyticAt ℝ (fun v : Plane => embed (v + H.b)) u :=
    (analytic_embed _).comp_of_eq (analyticAt_id.add analyticAt_const) rfl
  have hh : AnalyticAt ℝ (fun u => H.e • embed (u + H.b)) u :=
    (show AnalyticAt ℝ (fun _ : Plane => H.e) u from analyticAt_const).smul h
  exact (H.k.rev.analytic_turn _).comp hh

theorem mem_sphere (u : Plane) : H.lift u ∈ sphere :=
  H.k.rev.turn_sphere (sign_sphere H.sq (embed_upper _).1)

@[simp] theorem turn (u : Plane) : H.k.turn (H.lift u) = H.e • embed (u + H.b) :=
  H.k.turn_rev _

theorem lift_zn (u : Plane) : (H.k.turn (H.lift u)).2.2 ≠ 0 := by
  rw [H.turn]
  exact mul_ne_zero H.en (height_pos _).ne'

theorem project (u : Plane) : proj (H.k.turn (H.lift u)) = u + H.b := by
  rw [H.turn, sign_proj H.en, proj_embed]

theorem lc_of_pos {v : Space} (hv : v ∈ sphere) (hp : 0 < H.e * (H.k.turn v).2.2) :
    H.lift (H.coord v) = v := by
  have hu : H.e • H.k.turn v ∈ upper := ⟨sign_sphere H.sq (H.k.turn_sphere hv),hp⟩
  have he := embed_proj hu
  rw [sign_proj H.en] at he
  rw [lift,coord,sub_add_cancel,he,smul_smul,← pow_two,H.sq,one_smul,Axis.rev_turn]

theorem c0 : H.coord x = 0 := sub_self _

theorem l0 : H.lift 0 = x := by rw [← H.c0]; exact H.lc_of_pos (closure_upper H.mem).1 H.pos

theorem lc : ∀ᶠ v in 𝓝 x, v ∈ closure upper → H.lift (H.coord v) = v := by
  have h : ContinuousAt (fun y => H.e * (H.k.turn y).2.2) x :=
    continuousAt_const.mul (H.k.analytic_turn x).continuousAt.snd.snd
  exact eventually_of_mem (h (Ioi_mem_nhds H.pos)) fun _ hp hv => H.lc_of_pos (closure_upper hv).1 hp

variable {P Q : Poly} (w : Form P Q)

def speed (u : Plane) := rate w.degree (H.k.turn (H.lift u)).2.2

def patch : Surface.Patch upper x where
  coord := H.coord
  lift := H.lift
  ac := H.ac
  al := H.al 0
  c0 := H.c0
  l0 := H.l0
  cl := .of_forall (fun u => by rw [coord,H.project,add_sub_cancel_right])
  lc := H.lc
  interior := by
    refine .of_forall fun u hu => ?_
    filter_upwards [(H.al u).continuousAt.snd.snd (Ioi_mem_nhds hu.2)] with v hv
    exact ⟨H.mem_sphere _,hv⟩
  P := Resolution.centered (w.generator H.k).1 H.b
  Q := Resolution.centered (w.generator H.k).2 H.b
  rate := H.speed w
  ar := by
    have ha : AnalyticAt ℝ (fun u => (H.k.turn (H.lift u)).2.2) 0 :=
      analyticAt_snd.comp (analyticAt_snd.comp ((H.k.analytic_turn _).comp (H.al 0)))
    exact (ha.pow _).div (ha.pow _) (pow_ne_zero _ (H.lift_zn _))
  nz := rate_ne_zero _ (H.lift_zn _)

theorem finite (hr : IsRelPrime P Q) :
    (Resolution.zeros (H.patch w).P (H.patch w).Q).Finite :=
  Resolution.finite_centered (w.finite_generator_zeros hr H.k) H.b

theorem eval_centered (p : Poly) (u b : Plane) : eval (Resolution.centered p b) u = eval p (u+b) := by
  have h := Resolution.v2_centered p b u.1 u.2
  simp only [← Complex.ofReal_add,v2_real] at h
  exact Complex.ofReal_injective h

theorem model (u : Plane) :
    (H.patch w).model u = H.speed w u • field (w.generator H.k).1 (w.generator H.k).2 (u+H.b) := by
  simp [Surface.Patch.model,patch,field,eval_centered]

end Hemisphere
end
end Dulac.Geometry
