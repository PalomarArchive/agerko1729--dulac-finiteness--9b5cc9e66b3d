module

public import Dulac.Algebra.UnitParam

@[expose] public section

/-!
# Evaluation at a monomial times a positive unit (6.12)

A unit need only be real at the points where the real substitution
is requested. The chamber representatives may be complex elsewhere.
-/

noncomputable section

open Filter Topology
open scoped NNReal

namespace Dulac.Algebra

variable {m n : ℕ}

def Param.monomial {A : Region m} {G : Grids m} {H : Grids n} {r : ℝ} (p : Param A G r)
    (M : Rows m n) (hm : ∀ i, ∃ j, 0 < M i j) (b : Point m) (hg : MapsGrid M G H) :
    Param (A.target M b) H r where
  term k := (p.term k).monomial M hm b hg
  ρ := p.ρ
  pos := p.pos
  summable := p.summable

theorem InParam.monomial {F : Point m → ℂ → ℂ} (hf : InParam F) (M : Rows m n)
    (hM : ∀ i, ∃ j, 0 < M i j) {c : Point m} (hc : ∀ i, 0 < c i) :
    InParam (fun x => F (mapInput M c x)) := by
  obtain ⟨D, hD⟩ := hf
  obtain ⟨H, hH, hg⟩ := exists_mapsGrid M D.grids D.generated
  obtain ⟨A, r, p, hA, _⟩ := hD D.center D.center_mem
  have he : ∀ᶠ d in orthant n, mapDir M d ∈ box m D.ε :=
    (tendsto_mapDir M hM).eventually <| eventually_orthant.mpr ⟨_, D.ε_pos, fun _ h => h⟩
  obtain ⟨ε, hε, he⟩ := eventually_orthant.mp he
  obtain ⟨η, hη, hle, hsize⟩ := exists_direction_size (A.targetWeights M) hε
  let E : ChamberData n :=
    ⟨H, hH, A.targetWeights M, fun _ => A.targetκ M, fun _ => A.targetκ_pos M, η, hη, hsize⟩
  refine ⟨E, fun d hd => ?_⟩
  have hx := he d (box_mono hle hd)
  obtain ⟨B, s, q, hB, heq⟩ := hD (mapDir M d) hx
  refine ⟨B.target M (shift c), s, q.monomial M hM (shift c) hg, ?_, ?_⟩
  · exact ⟨Region.targetWeights_congr M (hB.1.trans hA.1.symm),
      fun _ => Region.targetκ_congr M (fun i => (hB.2 i).trans (hA.2 i).symm)⟩
  have ht : Tendsto (fun x => (mapInput M c x.1, x.2)) (joint n) (joint m) :=
    ((tendsto_mapInput M hM hc).comp tendsto_fst).prodMk tendsto_snd
  filter_upwards [tendsto_fst.eventually (eventually_pos n), ht.eventually heq] with x hp hv
  change q.value (pull M (shift c) (Region.coords d x.1)) x.2 = _
  rw [pull_coords M hc d hp]
  exact hv

theorem InChamber.shift_power {f : Point 1 → ℂ} (hf : InChamber f) (b : Exponent n)
    (hb : b ≠ 0) {c : ℝ} (hc : 0 < c) :
    ∃ F : Point n → ℂ → ℂ, InParam F ∧
      (∀ᶠ x in joint n, x.2.im = 0 →
        F x.1 x.2 = f (fun _ => c * Dulac.Algebra.monomial x.1 b * (1 + x.2.re))) ∧
      Tendsto (fun x => deriv (F x) 0) (orthant n) (𝓝 0) := by
  obtain ⟨H, hH, hv, ht⟩ := hf.shift_unit
  let M : Rows 1 n := fun _ => b
  have hm : ∀ i, ∃ j, 0 < M i j := by
    intro i
    by_contra! hn
    exact hb (funext fun j => le_antisymm (hn j) zero_le)
  let k : Point 1 := fun _ => c
  have hk : ∀ i, 0 < k i := fun _ => hc
  have hg := tendsto_mapInput M hm hk
  have he : Tendsto (fun x => (mapInput M k x.1, x.2)) (joint n) (joint 1) :=
    (hg.comp tendsto_fst).prodMk tendsto_snd
  exact ⟨_, hH.monomial M hm hk, he.eventually hv, ht.comp hg⟩

theorem InChamber.eval_unit {f : Point 1 → ℂ} (hf : InChamber f) (b : Exponent n)
    (hb : b ≠ 0) {c : ℝ} (hc : 0 < c) {u : Point n → ℂ}
    (hu : InChamber u) (ht : Tendsto u (orthant n) (𝓝 1)) :
    ∃ F : Point n → ℂ, InChamber F ∧
      ∀ᶠ x in orthant n, (u x).im = 0 → F x = f (fun _ => c * Dulac.Algebra.monomial x b * (u x).re) := by
  obtain ⟨H, hH, he, _⟩ := hf.shift_power b hb hc
  have hv : InChamber (fun x => u x - 1) := hu.sub (InChamber.const 1)
  have hs : Tendsto (fun x => u x - 1) (orthant n) (𝓝 0) := by simpa using ht.sub_const 1
  refine ⟨_, hH.eval hv hs, ?_⟩
  filter_upwards [(tendsto_id.prodMk hs).eventually he] with x hx hi
  simpa using hx (by simp [hi])

end Dulac.Algebra
