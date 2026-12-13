module

public import Dulac.Dynamics.NodeTail

@[expose] public section

/-!
# The first integral on a confined trajectory

On an expanding side a solution cannot cross the strong axis.
The rectangular first integral is constant along every confined
arc on that side, and vanishes on regular outgoing tails.
-/

namespace Dulac.SaddleNode

open Set Function Filter Surface
open scoped Topology

variable {X : Plane → Plane} {w B : Plane → ℝ} {k : ℕ} {P : Polynomial ℝ}

/-- The square may straddle the axis. The first integral is used
only on its positive half. -/
structure Window (X : Plane → Plane) (w : Plane → ℝ) (S : Passage k P B) where
  U : Set Plane
  origin : U ∈ 𝓝 0
  open_U : IsOpen U
  analytic : AnalyticOnNhd ℝ X U
  model : ∀ p ∈ U, Models X w k P B p
  speed : ∀ p ∈ U, w p ≠ 0
  bounds : ∀ p ∈ U, p.1 < S.r ∧ p.2 ∈ Ioo (-S.s) S.s

theorem Passage.window (S : Passage k P B) (hX : AnalyticAt ℝ X 0)
    (hm : ∀ᶠ p in 𝓝 0, Models X w k P B p) (hw : w 0 ≠ 0) : Nonempty (Window X w S) := by
  have he : ∀ᶠ p : Plane in 𝓝 0, p.1 < S.r ∧ p.2 ∈ Ioo (-S.s) S.s :=
    prod_mem_nhds (Iio_mem_nhds S.rp) (Ioo_mem_nhds (neg_neg_of_pos S.sp) S.sp)
  obtain ⟨U,hU,ho,h₀⟩ := mem_nhds_iff.mp
    (hX.eventually_analyticAt.and (hm.and ((hm.self_of_nhds.1.eventually_ne hw).and he)))
  exact ⟨⟨U,ho.mem_nhds h₀,ho,fun _ h => (hU h).1,fun _ h => (hU h).2.1,
    fun _ h => (hU h).2.2.1,fun _ h => (hU h).2.2.2⟩⟩

namespace Window

variable {S : Passage k P B} (V : Window X w S)

theorem region_mem {p : Plane} (h : p ∈ V.U) (hp : 0 < p.1) :
    p ∈ region S.r S.s := ⟨⟨hp,(V.bounds _ h).1⟩,(V.bounds _ h).2⟩

theorem invariant {a b : ℝ} {γ : ℝ → Plane} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt γ (X (γ t)) t ∧ γ t ∈ V.U) (hp : 0 < (γ b).1) :
    γ a ∈ region S.r S.s ∧ S.I (γ a) = S.I (γ b) := by
  have hpos (t : ℝ) (ht : t ∈ Icc a b) : γ t ∈ region S.r S.s := by
    obtain ⟨u,hu,he⟩ := first_segment (w := w) (P := P) (k := k) (B := B) ht.2 (fun s hs =>
      let h := hd s ⟨ht.1.trans hs.1,hs.2⟩
      ⟨h.1,V.model _ h.2⟩)
    exact V.region_mem (hd t ht).2 (pos_of_mul_pos_right (he ▸ hp) hu.le)
  refine ⟨hpos a (left_mem_Icc.mpr hab),(constant_segment (f := S.I ∘ γ) hab ?_).symm⟩
  intro t ht
  have hh := (S.diff _ (hpos t ht)).hasFDerivAt.comp_hasDerivAt t (hd t ht).1
  rwa [(V.model _ (hd t ht).2).2,map_smul,S.invariant _ (hpos t ht),smul_zero] at hh

theorem integral_runs {p q : Plane} (h : Runs X V.U p q) (hq : 0 < q.1) :
    p ∈ region S.r S.s ∧ S.I p = S.I q := by
  obtain ⟨T,γ,hT,h₀,h₁,h⟩ := h
  simpa only [h₀,h₁] using V.invariant hT.le h (by rwa [h₁])

include V in
theorem tail_zero {γ : ℝ → Plane} (h : Approaches X atBot γ) :
    ∀ᶠ t in atBot, 0 < (γ t).1 → S.I (γ t) = 0 := by
  obtain ⟨T,hT⟩ := eventually_atBot.mp (h.2.and (h.1.eventually V.origin))
  filter_upwards [eventually_le_atBot T] with t ht hpos
  have he : ∀ᶠ s in atBot, γ s ∈ region S.r S.s ∧ S.I (γ s) = S.I (γ t) := by
    filter_upwards [eventually_le_atBot t] with s hs
    exact V.invariant hs (fun u hu =>
      let h := hT u (hu.2.trans ht)
      ⟨h.1.1,h.2⟩) hpos
  have hlim := S.zero.comp (tendsto_nhdsWithin_iff.mpr ⟨h.1,he.mono fun _ h => h.1⟩)
  exact tendsto_nhds_unique tendsto_const_nhds (hlim.congr' (he.mono fun _ h => h.2))

end Window
end Dulac.SaddleNode
