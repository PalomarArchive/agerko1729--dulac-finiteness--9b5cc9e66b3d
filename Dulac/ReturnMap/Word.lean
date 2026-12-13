module

public import Dulac.ReturnMap.Rates
public import Dulac.ReturnMap.Displacement

@[expose] public section

/-!
# Cyclic cuts and heights (§6.4)

`Letter` records order and growth, not admissibility in Definition 6.1.
For words of zero total height, the theorem below therefore takes an
alphabet and a representation theorem for its balanced nonnegative words.
No representation hypothesis is needed at nonzero height.
-/

namespace Dulac.ReturnMap

open Function Filter
open scoped Topology

/-- A letter with a known shift of iterated logarithms. -/
structure Letter where
  map : ℝ → ℝ
  inc : IncreasingGerm map
  up : ℕ
  down : ℕ
  shift : Shift map up down

variable {f g : ℝ → ℝ} {a ρ : ℝ}

def Letter.power (hf : IncreasingGerm f) (ha : 0 < a) (hρ : 0 < ρ)
    (hl : Tendsto (fun x => f x / x ^ ρ) right (𝓝 a)) : Letter :=
  ⟨f, hf, 0, 0, shift_power hf.tends ha hρ hl⟩

def Letter.contracting (hf : IncreasingGerm f) (ha : 0 < a) (hρ : 0 < ρ)
    (hl : Tendsto (fun x => level 1 (f x) * x ^ ρ) right (𝓝 a)) : Letter :=
  ⟨f, hf, 1, 0, shift_exponential hf.tends ha hρ hl⟩

def Letter.inverse (l : Letter) (hg : IncreasingGerm g) (he : ∀ᶠ x in right, l.map (g x) = x) :
    Letter :=
  ⟨g, hg, l.down, l.up, l.shift.inverse hg.tends he⟩

/-- The list of marked passages in chronological order. -/
abbrev Word := List Letter

namespace Word

def run : Word → ℝ → ℝ
  | [] => id
  | l :: w => run w ∘ l.map

def total (p : Letter → ℕ) (w : Word) : ℕ := (w.map p).sum

def height (w : Word) : ℤ := (total Letter.up w : ℤ) - total Letter.down w

@[simp] theorem height_nil : height [] = 0 := rfl

@[simp] theorem height_append (u v : Word) : height (u ++ v) = height u + height v := by
  simp only [height, total, List.map_append, List.sum_append, Nat.cast_add]
  omega

theorem height_cons (l : Letter) (w : Word) : height (l :: w) = height [l] + height w :=
  height_append [l] w

theorem inc (w : Word) : IncreasingGerm (run w) := by
  induction w with
  | nil => exact IncreasingGerm.id
  | cons l w ih => exact ih.comp l.inc

theorem shift (w : Word) : Shift (run w) (total Letter.up w) (total Letter.down w) := by
  induction w with
  | nil => exact Shift.id
  | cons l w ih =>
    have h := ih.comp l.shift l.inc.tends
    rw [add_comm _ l.up, add_comm _ l.down] at h
    simpa only [run, total, List.map_cons, List.sum_cons] using h

theorem below {w : Word} (h : 0 < height w) : ∀ᶠ x in right, run w x < x :=
  (shift w).below (inc w).tends (by unfold height at h; omega)

theorem above {w : Word} (h : height w < 0) : ∀ᶠ x in right, x < run w x :=
  (shift w).above (inc w).tends (by unfold height at h; omega)

theorem run_append (u v : Word) : run (u ++ v) = run v ∘ run u := by
  induction u with
  | nil => rfl
  | cons l u ih => simp only [List.cons_append, run, ih, Function.comp_assoc]

/-- Starting at s, the height at each cut (including both ends) is nonnegative. -/
def Nonnegative : Word → ℤ → Prop
  | [], s => 0 ≤ s
  | l :: w, s => 0 ≤ s ∧ Nonnegative w (s + height [l])

theorem Nonnegative.mono {w : Word} {a b : ℤ} (h : Nonnegative w a) (hab : a ≤ b) :
    Nonnegative w b := by
  induction w generalizing a b with
  | nil => exact le_trans h hab
  | cons l w ih => exact ⟨le_trans h.1 hab, ih h.2 (by omega)⟩

theorem Nonnegative.append {u v : Word} {s : ℤ}
    (hu : Nonnegative u s) (hv : Nonnegative v (s + height u)) : Nonnegative (u ++ v) s := by
  induction u generalizing s with
  | nil => simpa using hv
  | cons l u ih =>
    rw [height_cons, ← add_assoc] at hv
    exact ⟨hu.1, ih hu.2 hv⟩

/-- Split the walk at a lowest vertex. -/
theorem cut_min (w : Word) :
    ∃ u v, w = u ++ v ∧ Nonnegative u (-height u) ∧ Nonnegative v 0 := by
  induction w with
  | nil => exact ⟨[], [], rfl, le_rfl, le_rfl⟩
  | cons l w ih =>
    obtain ⟨u, v, rfl, hu, hv⟩ := ih
    by_cases h : height [l] + height u ≤ 0
    · refine ⟨l :: u, v, rfl, ?_, hv⟩
      rw [height_cons]
      exact ⟨by omega, hu.mono (by omega)⟩
    · refine ⟨[], l :: (u ++ v), rfl, le_rfl, le_rfl, ?_⟩
      exact (hu.mono (by omega)).append (hv.mono (by omega))

theorem rotation {w : Word} (h : 0 ≤ height w) :
    ∃ u v, w = u ++ v ∧ Nonnegative (v ++ u) 0 := by
  obtain ⟨u, v, rfl, hu, hv⟩ := cut_min w
  rw [height_append] at h
  exact ⟨u, v, rfl, hv.append (hu.mono (by omega))⟩

/-- The remaining analytic obligation applies only to words in this alphabet. -/
def BalancedRepresentations (A : Set Letter) : Prop :=
  ∀ w : Word, (∀ l ∈ w, l ∈ A) → height w = 0 → Nonnegative w 0 → Represented (run w)

/-- Theorem 6.31 reduced to the balanced, nonnegative case of (6.34). -/
theorem trichotomy {A : Set Letter} (hA : BalancedRepresentations A)
    (w : Word) (hw : ∀ l ∈ w, l ∈ A) : Trichotomy (run w) := by
  rcases lt_trichotomy (height w) 0 with hn | he | hp
  · exact Or.inr (Or.inl (above hn))
  · obtain ⟨u, v, rfl, hpos⟩ := rotation he.ge
    have hr : height (v ++ u) = 0 := by rw [height_append, add_comm, ← height_append, he]
    have hm : ∀ l ∈ v ++ u, l ∈ A := by
      intro l hl
      exact hw l (List.mem_append.mpr (List.mem_append.mp hl).symm)
    have h := (hA (v ++ u) hm hr hpos).trichotomy
    rw [run_append] at h ⊢
    exact (inc u).unrotate (inc v) h
  · exact Or.inr (Or.inr (below hp))

end Word
end Dulac.ReturnMap
