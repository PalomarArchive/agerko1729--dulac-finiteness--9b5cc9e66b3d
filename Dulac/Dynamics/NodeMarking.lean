module

public import Dulac.Dynamics.NodeWindow

@[expose] public section

/-!
# Continuation to the rectangular sections

Short analytic trajectories extend the two section centres
slightly. The continuation maps from the prescribed transverse
sections to the corresponding rectangular sections are analytic
and have nonzero slope.
-/

namespace Dulac.SaddleNode.Window

open Set Function Filter Surface
open scoped Topology

variable {X : Plane → Plane} {w B : Plane → ℝ} {k : ℕ} {P : Polynomial ℝ}
  {S : Passage k P B} (V : Window X w S)

private theorem short_run {p : Plane} {U : Set Plane} (hX : AnalyticAt ℝ X p)
    (hU : U ∈ 𝓝 p) : ∃ q ∈ U, Runs X U p q := by
  let F (z : ℝ × Plane) := X z.2
  have hF : AnalyticAt ℝ F (0,p) := hX.comp_of_eq analyticAt_snd rfl
  obtain ⟨f,A,hA,δ,hδ,hf⟩ := GermFlow.analytic_local hF
  let γ := fun t => f ((0,p),t)
  obtain ⟨h₀,hd⟩ := hf (0,p) (mem_of_mem_nhds hA)
  have ht : ∀ᶠ t in 𝓝 0, HasDerivAt γ (X (γ t)) t :=
    (show ∀ᶠ t in 𝓝 0, t ∈ Ioo (-δ) δ from Ioo_mem_nhds (neg_neg_of_pos hδ) hδ).mono
      fun t ht => (hd t ht).2
  have hm : ∀ᶠ t in 𝓝 0, γ t ∈ U := ht.self_of_nhds.continuousAt (by change U ∈ 𝓝 (f ((0,p),0)); rwa [h₀])
  obtain ⟨r,hr,hd⟩ := small_interval (ht.and hm)
  have h (t : ℝ) (ht : t ∈ Icc 0 (r/2)) := hd t ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact ⟨γ (r/2),(h (r/2) ⟨by linarith,le_rfl⟩).2,r/2,γ,by positivity,h₀,rfl,h⟩

private theorem horizontal {c : ℝ} (hX : (X (0,c)).2 ≠ 0) :
    Nonempty (MarkedSection X (fun t => (t,c))) := by
  refine ⟨⟨analyticAt_id.prod analyticAt_const,Prod.snd,Prod.fst,
    analyticAt_snd,?_,analyticAt_fst,rfl,Eventually.of_forall fun _ h => Prod.ext rfl h.symm⟩⟩
  rw [fderiv_snd]
  exact hX

private theorem vertical {d y : ℝ} (hX : (X (d,y)).1 ≠ 0) :
    Nonempty (MarkedSection X (fun t => (d,y+t))) := by
  refine ⟨⟨analyticAt_const.prod (analyticAt_const.add analyticAt_id),Prod.fst,fun p => p.2 - y,
    analyticAt_fst,?_,analyticAt_snd.sub analyticAt_const,by simp,?_⟩⟩
  · rw [fderiv_fst]
    simpa using hX
  exact Eventually.of_forall fun _ h => Prod.ext h.symm (by simp)

theorem entry {σ : ℝ → Plane} (hs : TransverseArc X σ) (h₀ : σ 0 ∈ V.U)
    (hx : (σ 0).1 = 0) (hy : 0 < (σ 0).2) (hn : P.eval 0 ≠ 0) :
    ∃ c ∈ Ioo 0 S.s, ∃ f : ℝ → ℝ, MarkChange f ∧
      ∀ᶠ t in 𝓝 0, Runs X V.U (f t,c) (σ t) := by
  have h : V.U ∩ {p | 0 < p.2} ∈ 𝓝 (σ 0) :=
    inter_mem (V.open_U.mem_nhds h₀) (continuous_snd.continuousAt (Ioi_mem_nhds hy))
  obtain ⟨q,⟨hq,hq'⟩,hr⟩ := short_run (V.analytic _ h₀).neg h
  replace hr := hr.mono inter_subset_left
  obtain ⟨u,hu,he⟩ := first_runs (fun p hp => (V.model p hp).neg) hr
  rw [hx,mul_zero] at he
  have hqeq : (0,q.2) = q := Prod.ext he.symm rfl
  have htr : ((-X) (0,q.2)).2 ≠ 0 := by
    rw [hqeq,Pi.neg_apply,(V.model _ hq).axis he]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (V.speed _ hq) hn) hq'.ne')
  obtain ⟨M⟩ := horizontal htr
  obtain ⟨f,hf,hf₀,hdf,hf'⟩ := analytic_transition hs.neg M V.open_U V.analytic.neg (by rwa [hqeq])
  exact ⟨_,⟨hq',(V.bounds _ hq).2.2⟩,f,⟨hf,hf₀,hdf⟩,hf'.mono fun _ h => by simpa using h.reverse⟩

theorem exit {τ : ℝ → Plane} (ht : TransverseArc X τ) (h₀ : τ 0 ∈ V.U)
    (hx : 0 < (τ 0).1) (he : S.I (τ 0) = 0) :
    ∃ d ∈ Ioo 0 S.r, ∃ y ∈ Ioo (-S.s) S.s, S.I (d,y) = 0 ∧
      ∃ g : ℝ → ℝ, MarkChange g ∧ ∀ᶠ t in 𝓝 0, Runs X V.U (τ t) (d,y+g t) := by
  have h : V.U ∩ {p | 0 < p.1} ∈ 𝓝 (τ 0) :=
    inter_mem (V.open_U.mem_nhds h₀) (continuous_fst.continuousAt (Ioi_mem_nhds hx))
  obtain ⟨q,⟨hq,hq'⟩,hr⟩ := short_run (V.analytic _ h₀) h
  replace hr := hr.mono inter_subset_left
  have hz : S.I q = 0 := (V.integral_runs hr hq').2.symm.trans he
  have htr : (X (q.1,q.2)).1 ≠ 0 := by
    rw [Prod.mk.eta,(V.model _ hq).first]
    exact mul_ne_zero (mul_ne_zero (V.speed _ hq) (pow_ne_zero _ hq'.ne')) hq'.ne'
  obtain ⟨M⟩ := vertical htr
  obtain ⟨g,hg,hg₀,hdg,hg'⟩ := analytic_transition ht M V.open_U V.analytic (by simpa using hr)
  exact ⟨q.1,⟨hq',(V.bounds _ hq).1⟩,q.2,(V.bounds _ hq).2,hz,g,⟨hg,hg₀,hdg⟩,hg'⟩

end Dulac.SaddleNode.Window
