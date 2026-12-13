module

public import Dulac.Dynamics.GateMap

@[expose] public section

/-!
# The regular gate transitions are positive analytic germs

Reverse time to obtain an inverse passage. The two compositions
are the identity on the selected crossings, hence analytically
near the limiting section point. The choice of gate orientations
then forces a positive derivative.
-/

namespace Dulac

open Set Filter Function TopologicalSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : E → E} {D S s : Set E} {x : E}

theorem IsPeriodicOrbit.reverse (h : IsPeriodicOrbit X s) : IsPeriodicOrbit (-X) s :=
  h.smul (f := fun _ => (-1:ℝ)) continuousOn_const (fun _ _ => by norm_num) (by simp)

theorem ContainsTransversalAt.reverse (h : ContainsTransversalAt X D S x) :
    ContainsTransversalAt (-X) D S x := by
  obtain ⟨U,g,L,ho,hx,hc,hz,hd,hne,hm⟩ := h
  exact ⟨U,g,L,ho,hx,hc,hz,hd,by simpa using hne,hm⟩

namespace Surface

noncomputable section

def Patch.reverse (B : Patch D x) : Patch D x :=
  {B with rate := -B.rate, ar := B.ar.neg, nz := neg_ne_zero.mpr B.nz}

theorem Patch.Models.reverse {B : Patch D x} (h : B.Models X) : B.reverse.Models (-X) := by
  filter_upwards [h] with y hy hm
  simp [Patch.vector,Patch.model,Patch.reverse,hy hm]

theorem Atlas.reverse (h : Atlas X D) : Atlas (-X) D := by
  intro x hx
  obtain ⟨B,hB⟩ := h x hx
  exact ⟨B.reverse,hB.reverse⟩

def SectionAt.reverse (A : SectionAt X D S x) : SectionAt (-X) D S x where
  height := A.height
  arc := A.arc
  coord := A.coord
  base := A.base
  height_an := A.height_an
  tr := by simpa using A.tr
  arc_an := A.arc_an
  coord_an := A.coord_an
  maps := A.maps
  level := A.level
  covers := A.covers
  transversal := fun y hy hc => (A.transversal y hy hc).reverse
  single := fun K hk => A.single K (by simpa using hk.reverse)
  on_level := A.on_level

variable {K : ℕ → NonemptyCompacts E}

def Gate.reverse (A : Gate X D K x) : Gate (-X) D K x :=
  ⟨A.locus,A.chart.reverse,A.seq,A.tends,A.visits⟩

variable [CompleteSpace E] {γ : ℝ → E} {a b : ℝ}

theorem Gate.regular_map (A : Gate X D K (γ a)) (B : Gate X D K (γ b))
    (ha : A.Oriented) (hb : B.Oriented) (h : Atlas X D)
    (hK : ∀ i, IsPeriodicOrbit X (K i)) (hm : ∀ i, (K i : Set E) ⊆ D)
    (hd : ∀ t, HasDerivAt γ (X (γ t)) t) (hγ : ∀ t, γ t ∈ closure D) (hab : a < b) :
    ∃ f : ℝ → ℝ, AnalyticAt ℝ f 0 ∧ f 0 = 0 ∧ 0 < deriv f 0 ∧ A.Tracks B f := by
  obtain ⟨p,hp,hp'⟩ := h.event hd hγ hab B.chart.height_an B.chart.tr
  obtain ⟨f,hf,hf₀,htracks⟩ := A.map_of_event B hK hm hp hp'
  have hd' (t : ℝ) : HasDerivAt (fun s => γ (-s)) ((-X) (γ (-t))) t := by
    simpa only [comp_def,neg_one_smul,Pi.neg_apply] using (hd (-t)).scomp t (hasDerivAt_neg t)
  obtain ⟨q,hq,hq'⟩ := h.reverse.event hd' (fun t => hγ (-t)) (neg_lt_neg hab)
    (g := A.chart.height) (by simpa using A.chart.height_an) (by simpa using A.chart.tr)
  simp only [neg_neg] at hq hq'
  obtain ⟨g,hg,hg₀,hinv⟩ := B.reverse.map_of_event A.reverse (fun i => (hK i).reverse) hm hq hq'
  have he : g ∘ f =ᶠ[𝓝 0] id := by
    apply A.identity (hg.comp_of_eq hf hf₀) analyticAt_id
    filter_upwards [htracks.agree,hinv.agree] with i h₁ h₂
    exact (congrArg g h₁).trans h₂
  have hne : deriv f 0 ≠ 0 := by
    have hdg : HasDerivAt g (deriv g 0) (f 0) := by
      rw [hf₀]
      exact hg.differentiableAt.hasDerivAt
    have heq := (hdg.comp 0 hf.differentiableAt.hasDerivAt).unique
      ((hasDerivAt_id (0:ℝ)).congr_of_eventuallyEq he)
    exact right_ne_zero_of_mul (heq.symm ▸ one_ne_zero)
  exact ⟨f,hf,hf₀,Gate.slope_pos ha hf.differentiableAt hf₀ hne
    ((htracks.agree.and hb).mono fun _ h => h.1.symm ▸ h.2),htracks⟩

end
end Surface
end Dulac
