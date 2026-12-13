module

public import Dulac.Saddle.ResonantValue

@[expose] public section

/-! # The homological equation along a normalized saddle trajectory -/

noncomputable section

open Set Filter Topology Dulac.Summability

namespace Dulac.Saddle.Resonance
open Axis

variable {P : Problem} {S : Solver P} (t : S.State)

def Problem.velocity (P : Problem) (b : ℝ) (z : Point) : Point :=
  (z.1,z.2*(-P.ρ.val + b*(P.w z)^P.k))

lemma along_term {γ : ℝ → Point} {u b : ℝ} (hv : HasDerivAt γ (P.velocity b (γ u)) u)
    (m n : ℕ) : HasDerivAt (Finite.term m n ∘ γ)
      ((m+n*(-P.ρ.val+b*(P.w (γ u))^P.k)) * Finite.term m n (γ u)) u := by
  have hh := (Finite.analytic_term m n (γ u)).differentiableAt.hasFDerivAt.comp_hasDerivAt u hv
  change HasDerivAt (Finite.term m n ∘ γ)
    (Finite.act (fun z ↦ -P.ρ.val+b*(P.w z)^P.k) (Finite.term m n) (γ u)) u at hh
  rwa [Finite.act_term] at hh

lemma along_mon {γ : ℝ → Point} {u b : ℝ} (hv : HasDerivAt γ (P.velocity b (γ u)) u)
    (i : Channel P.ρ) : HasDerivAt (i.mon ∘ γ)
      ((i.eigen+i.y*b*(P.w (γ u))^P.k) * i.mon (γ u)) u := by
  have h := along_term hv i.x i.y
  rw [show (i.x:ℝ)+i.y*(-P.ρ.val+b*(P.w (γ u))^P.k) =
    i.eigen + i.y*b*(P.w (γ u))^P.k by unfold Channel.eigen; ring] at h
  exact h

lemma along_base {γ : ℝ → Point} {u b : ℝ} (hv : HasDerivAt γ (P.velocity b (γ u)) u) :
    HasDerivAt (P.w ∘ γ) (P.ρ.q*b*(P.w (γ u))^(P.k+1)) u := by
  have h := along_term hv P.ρ.p P.ρ.q
  have he : (P.ρ.p:ℝ) = P.ρ.q * P.ρ.val := by simpa using P.ρ.resonance 1
  change HasDerivAt (P.w ∘ γ)
    ((P.ρ.p+P.ρ.q*(-P.ρ.val+b*(P.w (γ u))^P.k)) * P.w (γ u)) u at h
  rw [he] at h
  convert h using 1
  rw [pow_succ]
  ring

namespace Solver.State

private lemma eigen_eq : (t.i.eigen:ℂ) = P.ρ.q * P.c * (t.rate:ℂ) := by
  have hq : (P.ρ.q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr P.ρ.qp.ne'
  have he : t.i.eigen = P.ρ.q * P.c * t.rate := by
    unfold rate Channel.rate
    field_simp [P.leading]
  exact_mod_cast he

private lemma y_eq : (t.i.y:ℂ) = (P.ρ.q:ℂ) * (t.i.damping P.k - (P.k+1:ℕ)) := by
  have hq : (P.ρ.q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr P.ρ.qp.ne'
  have he : (t.i.y:ℝ) = P.ρ.q * (t.i.damping P.k - (P.k+1:ℕ)) := by
    unfold Channel.damping
    rw [add_sub_cancel_right]
    field_simp
  exact_mod_cast he

private lemma contraction {b a w : ℂ} (hw : w ∈ S.A.common) (hc : (P.c:ℂ) = b*(1-w*a)) :
    ((t.i.eigen:ℂ)+t.i.y*b*w^P.k) * t.correction.value w +
      P.ρ.q*b*w^(P.k+1) * deriv t.correction.value w =
    P.ρ.q*b*w^(P.k+1) * (t.p.value w +
      (t.i.damping P.k*w^P.k-t.rate*w*a)*t.solve.value w) := by
  classical
  by_cases h : t.i = 0
  · have hx : t.i.x = 0 := by rw [h]; rfl
    have hy : t.i.y = 0 := by rw [h]; rfl
    have he : t.i.eigen = 0 := by simp [Channel.eigen,hx,hy]
    have hd : deriv t.correction.value w = t.p.value w := by
      rw [correction,ite_eq_left h]
      exact (t.p.hasDerivAt_primitive S.pos.le S.disk hw).deriv
    simp [he,hy,hd,t.solve_zero h,Solver.value_baseTerm]
  have hf : t.correction.value = fun z ↦ z^(P.k+1)*t.solve.value z := by
    funext z; simp [correction,h,Solver.value_times]
  have hd := ((hasDerivAt_pow (P.k+1) w).mul
    (t.solve.diff.differentiableAt (S.A.isOpen_common.mem_nhds hw)).hasDerivAt).deriv
  change deriv (fun z ↦ z^(P.k+1)*t.solve.value z) w = _ at hd
  have hop := (t.solve_spec h).2 w hw
  unfold Domain.op at hop
  rw [S.order] at hop
  rw [hf,hd,←hop,t.eigen_eq,t.y_eq,hc]
  dsimp only
  simp only [Nat.add_sub_cancel]
  ring

/-- Each path solves its input equation up to the children's residual. -/
theorem derivative {γ : ℝ → Point} {u b : ℝ} (hv : HasDerivAt γ (P.velocity b (γ u)) u)
    (hz : ‖γ u‖ ≤ 1) (hw : (P.w (γ u):ℂ) ∈ S.A.common)
    (hc : P.c = b*(1-P.w (γ u)*evaluate P.coupling (γ u))) :
    HasDerivAt (t.out ∘ γ) ((P.ρ.q:ℂ)*b*(P.w (γ u):ℂ)^(P.k+1)*t.residue (γ u)) u := by
  have hm := (along_mon hv t.i).ofReal_comp
  have hb := along_base hv
  have hh := (t.correction.diff.differentiableAt (S.A.isOpen_common.mem_nhds hw)).hasDerivAt.comp_ofReal
  have hd := hm.mul (hh.scomp u (h := P.w ∘ γ) hb)
  have he := t.contraction hw (show (P.c:ℂ) = (b:ℂ)*(1-(P.w (γ u):ℂ)*evaluate P.coupling (γ u))
    by exact_mod_cast hc)
  rw [t.residue_eq _ hz]
  convert hd using 1 <;> try rfl
  simp only [Function.comp_apply,Complex.real_smul]
  push_cast
  linear_combination -(t.i.mon (γ u):ℂ) * he

end Solver.State
end Dulac.Saddle.Resonance
