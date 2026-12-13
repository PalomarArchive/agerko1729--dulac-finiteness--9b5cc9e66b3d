module

public import Dulac.Recovery.GridShift
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Changes of finitely generated exponent grids
-/

noncomputable section

namespace Dulac.Recovery.Grid

/-- Nonnegative integral combinations of a finite family of positive reals. -/
def FG (G : Grid) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (g : ι → ℝ) (h : ∀ i, 0 < g i),
    G.points = (generated g h).points

namespace FG

variable {G H : Grid}

lemma of_generated {ι : Type} [Fintype ι] (g : ι → ℝ) (h : ∀ i, 0 < g i) :
    (generated g h).FG := ⟨ι,inferInstance,g,h,rfl⟩

lemma zero_mem (hG : G.FG) : 0 ∈ G.points := by
  obtain ⟨ι,_,g,h,hg⟩ := hG
  rw [hg]
  exact zero_mem_generated g h

lemma add_mem (hG : G.FG) {a b : ℝ} (ha : a ∈ G.points) (hb : b ∈ G.points) :
    a+b ∈ G.points := by
  obtain ⟨ι,_,g,h,hg⟩ := hG
  rw [hg] at ha hb ⊢
  exact add_mem_generated ha hb

lemma sum_mem (hG : G.FG) {ι : Type*} {f : ι → ℝ} {s : Finset ι}
    (hf : ∀ i ∈ s, f i ∈ G.points) : ∑ i ∈ s, f i ∈ G.points :=
  Finset.sum_induction _ _ (fun _ _ ha hb ↦ hG.add_mem ha hb) hG.zero_mem hf

lemma shift (hG : G.FG) (r : ℝ) :
    ∃ H : Grid, H.FG ∧ G.points ⊆ H.points ∧ ∀ a ∈ G.points, r ≤ a → a-r ∈ H.points := by
  obtain ⟨ι,_,g,h,hg⟩ := hG
  obtain ⟨J,_,g',h',hi,hs⟩ := generated_shift g h r
  rw [hg]
  exact ⟨_,of_generated g' h',hi,hs⟩

lemma merge (hG : G.FG) (hH : H.FG) :
    ∃ K : Grid, K.FG ∧ G.points ⊆ K.points ∧ H.points ⊆ K.points := by
  obtain ⟨ι,_,g,hg,hG⟩ := hG
  obtain ⟨J,_,h,hh,hH⟩ := hH
  let k := Sum.elim g h
  have hk : ∀ i, 0 < k i := by rintro (i|j); exact hg i; exact hh j
  refine ⟨generated k hk,of_generated k hk,?_,?_⟩
  · rw [hG]
    rintro x ⟨n,rfl⟩
    exact ⟨Sum.elim n (fun _ ↦ 0),by simp [count,Fintype.sum_sum_type,k]⟩
  · rw [hH]
    rintro x ⟨n,rfl⟩
    exact ⟨Sum.elim (fun _ ↦ 0) n,by simp [count,Fintype.sum_sum_type,k]⟩

lemma scale (hG : G.FG) {s : ℝ} (hs : 0 ≤ s) :
    ∃ K : Grid, K.FG ∧ ∀ a ∈ G.points, s*a ∈ K.points := by
  rcases hs.eq_or_lt with rfl | hs
  · exact ⟨G,hG,by simp [hG.zero_mem]⟩
  obtain ⟨ι,_,g,hg,hG⟩ := hG
  let k := fun i ↦ s*g i
  have hk : ∀ i, 0 < k i := fun i ↦ mul_pos hs (hg i)
  refine ⟨generated k hk,of_generated k hk,?_⟩
  rw [hG]
  rintro _ ⟨n,rfl⟩
  refine ⟨n,?_⟩
  simp [count,k,Finset.mul_sum,mul_left_comm]

lemma mergeFinite {ι : Type*} (s : Finset ι) (g : ι → Grid) (h : ∀ i ∈ s, (g i).FG) :
    ∃ K : Grid, K.FG ∧ ∀ i ∈ s, (g i).points ⊆ K.points := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨_,of_generated (fun _ : Unit ↦ 1) (fun _ ↦ zero_lt_one),by simp⟩
  | insert i s _ ih =>
    obtain ⟨K,hK,hg⟩ := ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    obtain ⟨L,hL,hl,hk⟩ := (h i (Finset.mem_insert_self ..)).merge hK
    refine ⟨L,hL,fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hl
    · exact (hg j hj).trans hk

lemma linearCombination {ι : Type*} [Fintype ι]
    (g : ι → Grid) (hg : ∀ i, (g i).FG) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) :
    ∃ K : Grid, K.FG ∧ ∀ a : ι → ℝ, (∀ i, a i ∈ (g i).points) →
      ∑ i, c i * a i ∈ K.points := by
  choose f hf h using fun i ↦ (hg i).scale (hc i)
  obtain ⟨K,hK,hm⟩ := mergeFinite Finset.univ f (fun i _ ↦ hf i)
  exact ⟨K,hK,fun a ha ↦ hK.sum_mem (fun i hi ↦ hm i hi (h i _ (ha i)))⟩

lemma common {ι : Type*} [Fintype ι] {G : ι → Grid} (hG : ∀ i, (G i).FG) :
    ∃ K : Grid, K.FG ∧ ∀ i, (G i).points ⊆ K.points := by
  obtain ⟨K,hK,hm⟩ := mergeFinite Finset.univ G (fun i _ ↦ hG i)
  exact ⟨K,hK,fun i ↦ hm i (Finset.mem_univ i)⟩

end FG
end Dulac.Recovery.Grid
