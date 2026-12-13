module

public import Dulac.Surface.Patch
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! # The closure of the graph of oriented directions

Lifting x away from the centre p adjoins the normalized vector x − p.
The new ambient space is a product. Its norm need not be Euclidean.
A separate analytic square of length supplies the normalization. -/

namespace Dulac.Surface

open Set Filter Function
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Energy (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  val : E → ℝ
  analytic : ∀ x, AnalyticAt ℝ val x
  nonneg : ∀ x, 0 ≤ val x
  pos : ∀ {x}, x ≠ 0 → 0 < val x
  scale : ∀ (t : ℝ) x, val (t • x) = t^2 * val x
  compact : IsCompact {x | val x ≤ 1}

namespace Energy

noncomputable section

variable (S : Energy E) (T : Energy F)

@[simp] theorem zero : S.val 0 = 0 := by simpa using S.scale 0 0

theorem continuous : Continuous S.val := continuous_iff_continuousAt.mpr fun x =>
  (S.analytic x).continuousAt

def real : Energy ℝ where
  val := fun x => x^2
  analytic := fun _ => analyticAt_id.pow 2
  nonneg := sq_nonneg
  pos := sq_pos_of_ne_zero
  scale := fun t x => mul_pow t x 2
  compact := by
    have he : {x : ℝ | x^2 ≤ 1} = Icc (-1) 1 := by
      ext x
      simp only [mem_ofPred_eq, mem_Icc]
      constructor
      · intro hx
        constructor <;> nlinarith
      · rintro ⟨hx,hy⟩
        nlinarith
    rw [he]
    exact isCompact_Icc

def prod : Energy (E × F) where
  val := fun u => S.val u.1 + T.val u.2
  analytic := fun u => ((S.analytic _).comp analyticAt_fst).add
    ((T.analytic _).comp analyticAt_snd)
  nonneg := fun _ => add_nonneg (S.nonneg _) (T.nonneg _)
  pos := by
    intro u hu
    by_cases h : u.1 = 0
    · exact add_pos_of_nonneg_of_pos (S.nonneg _) (T.pos (fun he => hu (Prod.ext h he)))
    · exact add_pos_of_pos_of_nonneg (S.pos h) (T.nonneg _)
  scale := fun t u => by simp [S.scale, T.scale, mul_add]
  compact := by
    refine (S.compact.prod T.compact).of_isClosed_subset
      (isClosed_le ((S.continuous.comp continuous_fst).add (T.continuous.comp continuous_snd))
        continuous_const) ?_
    intro u hu
    exact ⟨(le_add_of_nonneg_right (T.nonneg _)).trans hu, (le_add_of_nonneg_left (S.nonneg _)).trans hu⟩

def len (x : E) := Real.sqrt (S.val x)

theorem len_cont : Continuous S.len := Real.continuous_sqrt.comp S.continuous

theorem len_an {x : E} (h : x ≠ 0) : AnalyticAt ℝ S.len x :=
  (Real.contDiffAt_sqrt (S.pos h).ne').analyticAt.comp (S.analytic x)

theorem sq (x : E) : S.len x ^ 2 = S.val x := Real.sq_sqrt (S.nonneg x)

theorem len_pos {x : E} (h : x ≠ 0) : 0 < S.len x := Real.sqrt_pos.mpr (S.pos h)

@[simp] theorem len_zero : S.len 0 = 0 := by simp [len]

theorem len_scale (t : ℝ) (x : E) : S.len (t • x) = |t| * S.len x := by
  simp [len, S.scale, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]

def unit (v : E) := (S.len v)⁻¹ • v

theorem unit_an {v : E} (h : v ≠ 0) : AnalyticAt ℝ S.unit v :=
  ((S.len_an h).inv (S.len_pos h).ne').smul analyticAt_id

theorem unit_val {v : E} (h : v ≠ 0) : S.val (S.unit v) = 1 := by
  rw [unit, S.scale, ← S.sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (S.len_pos h).ne')]

def up (p x : E) : E × E := (x, S.unit (x - p))

theorem up_an {p x : E} (h : x ≠ p) : AnalyticAt ℝ (S.up p) x :=
  analyticAt_id.prod ((S.unit_an (sub_ne_zero.mpr h)).comp_of_eq (analyticAt_id.sub analyticAt_const) rfl)

def lifted (D : Set E) (p : E) := S.up p '' (D \ {p})

variable {D : Set E} {p : E} {y : E × E}

theorem compact_lifted (h : IsCompact (closure D)) : IsCompact (closure (S.lifted D p)) := by
  have hk := h.prod S.compact
  refine hk.of_isClosed_subset isClosed_closure (closure_minimal ?_ hk.isClosed)
  rintro _ ⟨x, ⟨hx,hn⟩,rfl⟩
  exact ⟨subset_closure hx, (S.unit_val (sub_ne_zero.mpr hn)).le⟩

theorem proj_mem (h : y ∈ closure (S.lifted D p)) : y.1 ∈ closure D := by
  apply closure_minimal (t := Prod.fst ⁻¹' closure D) _ (isClosed_closure.preimage continuous_fst) h
  rintro _ ⟨x, hx, rfl⟩
  exact subset_closure hx.1

theorem val_one (h : y ∈ closure (S.lifted D p)) : S.val y.2 = 1 := by
  apply closure_minimal (t := {w : E × E | S.val w.2 = 1}) _
    (isClosed_eq (S.continuous.comp continuous_snd) continuous_const) h
  rintro _ ⟨x, hx, rfl⟩
  exact S.unit_val (sub_ne_zero.mpr hx.2)

theorem ray (h : y ∈ closure (S.lifted D p)) : y.1 - p = S.len (y.1-p) • y.2 := by
  apply closure_minimal (t := {w : E × E | w.1 - p = S.len (w.1-p) • w.2}) _
    (isClosed_eq (continuous_fst.sub continuous_const)
      ((S.len_cont.comp (continuous_fst.sub continuous_const)).smul continuous_snd)) h
  rintro _ ⟨x, hx, rfl⟩
  exact (smul_inv_smul₀ (S.len_pos (sub_ne_zero.mpr hx.2)).ne' _).symm

theorem off (h : y ∈ closure (S.lifted D p)) (hn : y.1 ≠ p) : S.up p y.1 = y := by
  refine Prod.ext ?_ ?_
  · rfl
  change (S.len (y.1-p))⁻¹ • (y.1-p) = y.2
  conv_lhs => rhs; rw [S.ray h]
  exact inv_smul_smul₀ (S.len_pos (sub_ne_zero.mpr hn)).ne' _

end
end Energy
end Dulac.Surface
