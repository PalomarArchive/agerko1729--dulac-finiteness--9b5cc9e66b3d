module

public import Dulac.Saddle.Coordinates
public import Dulac.Saddle.Clock
public import Dulac.Saddle.Marking

@[expose] public section

/-!
# Passage in original time through the adapted sections

Removing the positive time factor on each orbit segment gives a
solution of the original differential equation up to its first exit.
-/

noncomputable section

open Set Filter Topology Dulac.Recovery

namespace Dulac.Saddle.Coordinates
open Axis

variable {X : Point → Point} {o : Point} {U : Set Point}

section Real
variable {ρ : ℝ}
  (C : Coordinates X o ρ U)

def entry (s : ℝ) := C.lift (s,1)

def exit (y : ℝ) := C.lift (1,y)

def Passes (s y : ℝ) : Prop :=
  ∃ T > 0, ∃ γ : ℝ → Point, γ 0 = C.entry s ∧ γ T = C.exit y ∧
    (∀ t ∈ Icc 0 T, γ t ∈ U ∧ HasDerivWithinAt γ (X (γ t)) (Icc 0 T) t ∧
      0 < (C.coord (γ t)).1 ∧ (C.coord (γ t)).1 ≤ 1 ∧
      0 < (C.coord (γ t)).2 ∧ (C.coord (γ t)).2 ≤ 1+C.data.δ) ∧
    (∀ t ∈ Ico 0 T, (C.coord (γ t)).1 < 1) ∧
    C.coord (γ 0) = (s,1) ∧ C.coord (γ T) = (1,y) ∧
    ∀ t ∈ Icc 0 T, C.lift (C.coord (γ t)) = γ t

end Real

variable {ρ : Ratio} (C : Coordinates X o ρ.val U)

theorem passes_of_prepared {s y : ℝ} (hp : C.data.passageRelation ρ s y) : C.Passes s y := by
  obtain ⟨x,hx,rfl,γ,h₀,h₁,hd,hlt⟩ := hp
  have hb (t : ℝ) (ht : t ∈ Icc 0 x) : ‖γ t‖ ≤ 2 := by
    obtain ⟨_,hx,hx',hy,hy'⟩ := hd t ht
    rw [Prod.norm_def,Real.norm_of_nonneg hx.le,Real.norm_of_nonneg hy.le,max_le_iff]
    constructor <;> linarith [C.data.small]
  let a (t : ℝ) := (C.speed (γ t))⁻¹
  have ha : ContinuousOn a (Icc 0 x) := by
    intro t ht
    have hp := C.pos _ (hb t ht)
    exact (((C.analytic _ (hb t ht)).2.2.continuousAt.comp_continuousWithinAt
      (hd t ht).1.continuousWithinAt).inv₀ hp.ne')
  obtain ⟨T,hT,k,hk₀,hkx,hk⟩ := clock hx ha (fun t ht ↦ inv_pos.mpr (C.pos _ (hb t ht)))
  have hm : MapsTo k (Icc 0 T) (Icc 0 x) := fun t ht ↦
    ⟨hk₀.symm.trans_le (k.monotone ht.1),(k.monotone ht.2).trans_eq hkx⟩
  let η := C.lift ∘ γ ∘ k
  have he (t : ℝ) (ht : t ∈ Icc 0 T) : C.coord (η t) = γ (k t) := C.right _ (hb _ (hm ht))
  refine ⟨T,hT,η,by simp [η,hk₀,h₀,entry],by simp [η,hkx,h₁,exit],?_,?_,?_,?_,?_⟩
  · intro t ht
    have hgz := hb _ (hm ht)
    rw [he t ht]
    refine ⟨C.mem _ hgz,?_,(hd _ (hm ht)).2⟩
    have hdk : HasDerivAt k (C.speed (γ (k t))) t := by simpa [a] using hk t ht
    have hdc := (hd _ (hm ht)).1.scomp t hdk.hasDerivWithinAt hm
    have h := (C.analytic _ hgz).1.differentiableAt.hasFDerivAt.comp_hasDerivWithinAt
      (f := γ ∘ k) t hdc
    rw [show C.data.field ρ = C.data.model ρ.val by rfl,C.model _ hgz] at h
    exact h
  · intro t ht
    rw [he t ⟨ht.1,ht.2.le⟩]
    exact hlt _ ⟨hk₀.symm.trans_le (k.monotone ht.1),(k.strictMono ht.2).trans_eq hkx⟩
  · rw [he 0 ⟨le_rfl,hT.le⟩,hk₀,h₀]
  · rw [he T ⟨hT.le,le_rfl⟩,hkx,h₁]
  · intro t ht; rw [he t ht]; rfl

theorem passage (hi : Irrational ρ.val) :
    ∃ (d : Core) (Q : Ser ρ.grid d ℂ), d.κ = 1/ρ.lower ∧
      Ser.coeff ρ.grid d ℂ 0 Q = 0 ∧ ‖Q‖ ≤ C.data.δ ∧
      ∀ x (hx : d.L < x), let q := Ser.point ρ.grid d ℂ ⟨(x:ℂ),d.real_mem hx⟩ Q
        q.im = 0 ∧ C.Passes (Real.exp (-x)) (Real.exp (-ρ.val*x)*(1+q.re)) := by
  obtain ⟨d,Q,hκ,hz,hb,h⟩ := C.data.passage ρ hi
  refine ⟨d,Q,hκ,hz,hb,fun x hx ↦ ⟨(h x hx).1,?_⟩⟩
  exact C.passes_of_prepared ⟨x,d.Lpos.trans hx,rfl,(h x hx).2⟩

theorem marked_passage (hi : Irrational ρ.val) (a b : Marking) :
    ∃ (d : Core) (Q : Ser ρ.grid d ℂ) (c : ℝ),
      d.κ = 1/ρ.lower ∧ 0 < c ∧ Ser.coeff ρ.grid d ℂ 0 Q = 0 ∧
      ∀ x (hx : d.L < x), let q := Ser.point ρ.grid d ℂ ⟨(x:ℂ),d.real_mem hx⟩ Q
        q.im = 0 ∧ ∃ y, C.Passes (a.toFun (Real.exp (-x))) y ∧
          b.toFun y = c * Real.exp (-ρ.val*x) * (1+q.re) := by
  obtain ⟨d,Q,c,hκ,hc,hz,h⟩ := C.data.marked_passage ρ hi a b
  refine ⟨d,Q,c,hκ,hc,hz,?_⟩
  intro x hx
  obtain ⟨hi,y,hy,he⟩ := h x hx
  exact ⟨hi,y,C.passes_of_prepared hy,he⟩

end Dulac.Saddle.Coordinates
