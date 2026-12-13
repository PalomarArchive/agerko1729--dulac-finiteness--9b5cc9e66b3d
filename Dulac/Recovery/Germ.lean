module

public import Dulac.Recovery.Pullback
public import Dulac.Recovery.Holomorphic

@[expose] public section

/-!
# Real germs represented on winding cores

The input of a real germ is the positive logarithmic coordinate. The
grid and winding parameter stay fixed while the baseline may increase.
-/

noncomputable section

open Filter Topology

namespace Dulac.Recovery

variable {G : Grid} {d e : Core} {κ : ℝ} {f g : ℝ → ℝ}

namespace Core

def deepen (d : Core) (L : ℝ) : Core :=
  ⟨max d.L L,d.κ,d.pos,d.lt.trans_le (le_max_left _ _)⟩

lemma deepen_subset (d : Core) (L : ℝ) : (d.deepen L).domain ⊆ d.domain :=
  d.nested (d' := d.deepen L) (le_max_left _ _) le_rfl

end Core

/-- The real germ is the restriction to the positive radial line. -/
def Represents (Q : Ser G d ℂ) (f : ℝ → ℝ) : Prop :=
  ∀ᶠ x : ℝ in atTop, Ser.value Q x = (f x : ℂ)

/-- Representative on some core with winding parameter `κ`. -/
def Lift (G : Grid) (κ : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (d : Core) (Q : Ser G d ℂ), d.κ = κ ∧ Represents Q f

namespace Represents

variable {Q : Ser G d ℂ}

lemma restrict (hf : Represents Q f) (he : e.domain ⊆ d.domain) :
    Represents (Ser.transport (ContinuousLinearMap.id ℂ ℂ) (Set.Subset.refl _) he Q) f := by
  filter_upwards [hf,eventually_gt_atTop e.L] with x hx hx'
  rw [Ser.value_eq (e.real_mem hx'),Ser.point_transport,ContinuousLinearMap.id_apply,
    ← Ser.value_eq (he (e.real_mem hx'))]
  exact hx

lemma limit (hf : Represents Q f) :
    Tendsto (fun x : ℝ ↦ (f x : ℂ)) atTop (𝓝 (Ser.coeff G d ℂ 0 Q)) := by
  let t := fun x : ℝ ↦ max (d.L+1) x
  have he (x : ℝ) : d.L < t x := (lt_add_one _).trans_le (le_max_left _ _)
  let T : ℝ → d.domain := fun x ↦ ⟨t x,d.real_mem (he x)⟩
  have ht : Tendsto t atTop atTop :=
    tendsto_atTop_mono' _ (Eventually.of_forall fun x ↦ le_max_right _ _) tendsto_id
  refine (Ser.tendsto_coeff_zero Q (T := T) ht).congr' ?_
  filter_upwards [hf,eventually_ge_atTop (d.L+1)] with x hx hx'
  change Ser.point G d ℂ ⟨(t x:ℂ),d.real_mem (he x)⟩ Q = _
  rw [← Ser.value_eq (d.real_mem (he x)),show t x = x from max_eq_right hx',hx]

lemma trace (hf : Represents Q f) {a : ℝ} (ha : Tendsto f atTop (𝓝 a)) :
    Ser.coeff G d ℂ 0 Q = a :=
  tendsto_nhds_unique hf.limit ((Complex.continuous_ofReal.tendsto a).comp ha)

end Represents

namespace Lift

lemma of_eventual (hf : Lift G κ f) (h : f =ᶠ[atTop] g) : Lift G κ g := by
  obtain ⟨d,Q,hk,hq⟩ := hf
  refine ⟨d,Q,hk,?_⟩
  filter_upwards [hq,h] with x hx he
  rwa [← he]

lemma pair (hf : Lift G κ f) (hg : Lift G κ g) :
    ∃ (d : Core) (P Q : Ser G d ℂ), d.κ = κ ∧ Represents P f ∧ Represents Q g := by
  obtain ⟨d,P,hd,hp⟩ := hf
  obtain ⟨e,Q,he,hq⟩ := hg
  let k := d.deepen e.L
  have hk : k.domain ⊆ e.domain :=
    e.nested (d' := k) (le_max_right _ _) (he.trans hd.symm).le
  exact ⟨k,_,_,hd,hp.restrict (d.deepen_subset _),hq.restrict hk⟩

lemma const (hG : G.FG) (hκ : 0 < κ) (a : ℝ) : Lift G κ (fun _ ↦ a) := by
  let d := Core.mk (κ+1) κ hκ (lt_add_one _)
  refine ⟨d,Ser.term ℂ d hG.zero_mem a,rfl,?_⟩
  filter_upwards [eventually_gt_atTop d.L] with x hx
  simp [Ser.value_eq (d.real_mem hx)]

lemma power (hκ : 0 < κ) {a : ℝ} (ha : a ∈ G.points) :
    Lift G κ (fun x ↦ Real.exp (-a*x)) := by
  let d := Core.mk (κ+1) κ hκ (lt_add_one _)
  refine ⟨d,Ser.term ℂ d ha 1,rfl,?_⟩
  filter_upwards [eventually_gt_atTop d.L] with x hx
  simp [Ser.value_eq (d.real_mem hx),Recovery.power,Complex.ofReal_exp]

lemma add (hf : Lift G κ f) (hg : Lift G κ g) : Lift G κ (fun x ↦ f x + g x) := by
  obtain ⟨d,P,Q,hk,hp,hq⟩ := hf.pair hg
  refine ⟨d,P+Q,hk,?_⟩
  filter_upwards [hp,hq,eventually_gt_atTop d.L] with x hx hy hz
  simp only [Ser.value_eq (d.real_mem hz)] at hx hy ⊢
  rw [map_add,hx,hy,Complex.ofReal_add]

lemma mul (hf : Lift G κ f) (hg : Lift G κ g) (hG : G.FG) :
    Lift G κ (fun x ↦ f x * g x) := by
  obtain ⟨d,P,Q,hk,hp,hq⟩ := hf.pair hg
  refine ⟨d,Ser.product (fun _ h _ h' ↦ hG.add_mem h h') P Q,hk,?_⟩
  filter_upwards [hp,hq,eventually_gt_atTop d.L] with x hx hy hz
  simp only [Ser.value_eq (d.real_mem hz)] at hx hy ⊢
  rw [Ser.point_product,hx,hy,Complex.ofReal_mul]

lemma analytic (hg : Lift G κ g) (hz : Tendsto g atTop (𝓝 0))
    (hf : AnalyticAt ℝ f 0) (hG : G.FG) : Lift G κ (f ∘ g) := by
  obtain ⟨d,P,hk,hp⟩ := hg
  obtain ⟨r,hr,ha⟩ := Ser.analytic_zero hG hf
  obtain ⟨L,hL⟩ := Ser.small_of_trace (f := P) (by simpa using hp.trace hz) hr
  let e := d.deepen L
  have he : e.domain ⊆ d.domain := d.deepen_subset L
  let Q := Ser.transport (ContinuousLinearMap.id ℂ ℂ) (Set.Subset.refl _) he P
  have hQ : ‖Q‖ ≤ r := by
    apply (BoundedContinuousFunction.norm_le hr.le).mpr
    intro z
    change ‖Ser.point G e ℂ z Q‖ ≤ _
    rw [show Q = _ from rfl,Ser.point_transport,ContinuousLinearMap.id_apply]
    exact hL _ ((le_max_right d.L L).trans z.property.1.le)
  obtain ⟨V,hV⟩ := ha e Q hQ
  refine ⟨e,V,hk,?_⟩
  filter_upwards [hp.restrict he,eventually_gt_atTop e.L] with x hx he
  rw [Ser.value_eq (e.real_mem he)] at hx ⊢
  exact hV _ _ hx

lemma shift_tendsto {a : ℝ} (h : Tendsto g atTop (𝓝 a)) :
    Tendsto (fun x : ℝ ↦ x + g x) atTop atTop :=
  tendsto_id.atTop_add h

lemma shift (hf : Lift G κ f) (hg : Lift G κ g) (hG : G.FG) :
    Lift G κ (fun x ↦ f (x+g x)) := by
  obtain ⟨d,P,Q,hk,hp,hq⟩ := hf.pair hg
  obtain ⟨L,hL⟩ := d.translate ‖Q‖
  let e := d.deepen L
  have he : e.domain ⊆ d.domain := d.deepen_subset L
  let V := Ser.transport (ContinuousLinearMap.id ℂ ℂ) (Set.Subset.refl _) he Q
  have h (z : e.domain) : z.val + Ser.point G e ℂ z V ∈ d.domain := by
    refine hL e (le_max_right _ _) le_rfl _ z.property _ ?_
    unfold V
    rw [Ser.point_transport,ContinuousLinearMap.id_apply]
    exact Ser.norm_point_le _ _
  obtain ⟨W,hW⟩ := Ser.pull hG P V h
  have hlim := (Complex.continuous_re.tendsto _).comp hq.limit
  have ht : Tendsto (fun x : ℝ ↦ x+g x) atTop atTop := shift_tendsto hlim
  refine ⟨e,W,hk,?_⟩
  filter_upwards [ht.eventually hp,hq.restrict he,eventually_gt_atTop e.L] with x hx hy hxe
  rw [Ser.value_eq (e.real_mem hxe)] at hy ⊢
  rw [hW,← Ser.value_eq (h _)]
  change Ser.value P ((x:ℂ) + Ser.point G e ℂ _ V) = _
  rw [hy,← Complex.ofReal_add,hx]

end Lift
end Dulac.Recovery
