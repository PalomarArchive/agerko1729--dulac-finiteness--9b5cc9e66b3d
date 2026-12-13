module

public import Dulac.Surface.Hemisphere
public import Dulac.Surface.Global

@[expose] public section

/-! # Resolution of the compactified polynomial vector field -/

namespace Dulac.Geometry

open Set Filter Function
open scoped Topology

noncomputable section

variable {P Q : Poly} {x : Space}

namespace Hemisphere

variable (H : Hemisphere x) (w : Form P Q)

theorem velocity (u : Plane) :
    w.velocity (H.lift u) = fderiv ℝ H.lift u ((H.patch w).model u) := by
  let V := (H.patch w).model u
  let γ := fun t : ℝ => u + t • V
  have h0 : γ 0 = u := by simp [γ]
  have hd : HasDerivAt γ V 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add u
  have hl : HasDerivAt (H.lift ∘ γ) (fderiv ℝ H.lift u V) 0 := by
    simpa only [h0] using (H.al (γ 0)).differentiableAt.hasFDerivAt.comp_hasDerivAt _ hd
  have ht := tangent_of_sphere hl (fun t => H.mem_sphere _)
  have hp := proj_deriv (H.k.turn_deriv hl) (H.lift_zn (γ 0))
  have he : proj ∘ H.k.turn ∘ H.lift ∘ γ = fun t => γ t + H.b := funext fun t => H.project _
  rw [he] at hp
  have heq := hp.unique (hd.add_const H.b)
  simp only [comp_apply,h0] at heq ht
  have hj := w.jac_turn H.k (H.mem_sphere u) (H.lift_zn u)
  rw [H.project] at hj
  have hh : H.k.turn (w.velocity (H.lift u)) = H.k.turn (fderiv ℝ H.lift u V) := by
    apply jac_inj (H.k.turn_sphere (H.mem_sphere u)) (H.lift_zn u)
      ((H.k.turn_dot _ _).trans (w.tangent _)) ((H.k.turn_dot _ _).trans ht)
    exact hj.trans ((H.model w u).symm.trans heq.symm)
  simpa using congrArg H.k.rev.turn hh

theorem models : (H.patch w).Models w.velocity := by
  filter_upwards [H.lc] with y hy hm
  exact (congrArg w.velocity (hy hm).symm).trans (H.velocity w (H.coord y))

def latitude (u : Plane) : ℝ := H.e * (H.k.sectionPoint (u+H.b)).2.2

theorem z_eq (u : Plane) : (H.lift u).2.2 = height (u+H.b) * H.latitude u := by
  unfold lift latitude
  generalize H.k = k
  cases k <;> simp [embed,Axis.sectionPoint,Axis.rev,Axis.turn] <;> ring

theorem line (t : ℝ) (v : Plane) :
    H.latitude (t • v) = H.latitude 0 + (H.latitude v - H.latitude 0)*t := by
  unfold latitude
  generalize H.k = k
  cases k <;> simp [Axis.sectionPoint,Axis.rev,Axis.turn] <;> ring

theorem boundary : (H.patch w).Boundary := by
  constructor
  · intro f hf _
    have ha : AnalyticAt ℝ (fun t => (H.lift (f t)).2.2) 0 :=
      analyticAt_snd.comp (analyticAt_snd.comp ((H.al _).comp hf))
    exact (Surface.positive_decided ha).congr (.of_forall fun t =>
      ⟨fun h => h.2, fun h => ⟨H.mem_sphere _, h⟩⟩)
  · intro hx v
    have hs := closure_upper H.mem
    have hz : x.2.2 = 0 := le_antisymm (not_lt.mp fun h => hx ⟨hs.1,h⟩) hs.2
    have he := H.z_eq 0
    rw [H.l0,hz] at he
    have hz' : H.latitude 0 = 0 := (mul_eq_zero.mp he.symm).resolve_left (height_pos _).ne'
    refine ⟨H.latitude v,.of_forall fun t h => ?_⟩
    have hh : 0 < (H.lift (t • v)).2.2 := h.2
    rw [H.z_eq,H.line,hz',sub_zero,zero_add] at hh
    exact (mul_pos_iff_of_pos_left (height_pos _)).mp hh

end Hemisphere

namespace Form

variable (w : Form P Q)

def phase : Surface.Phase where
  E := Space
  energy := .prod .real (.prod .real .real)
  D := upper
  compact := compact_upper
  X := w.velocity
  smooth := w.analytic_velocity.contDiff
  crossing := Surface.upper_crossing w

/-- Includes singularities at infinity and repeated singular directions. -/
theorem global_resolution (hr : IsRelPrime P Q) :
    ∃ W, Surface.Phase.Chain w.phase W ∧ W.Bounded 0 := by
  apply Surface.Phase.resolve
  intro x hx
  obtain ⟨H⟩ := Hemisphere.exists_at hx
  exact ⟨H.patch w,H.models w,H.boundary w,H.finite w hr⟩

theorem infinite_phase (h : w.upperCycles.Infinite) : (limitCyclesIn w.phase.X w.phase.D).Infinite := by
  refine h.mono ?_
  rintro K ⟨⟨hk,_,U,ho,hU,hi⟩,hup⟩
  exact ⟨hk,hup,U,ho,hU,fun A ha hd hu => hi _ ha (fun _ hv => (hd hv).1) hu⟩

end Form
end
end Dulac.Geometry
