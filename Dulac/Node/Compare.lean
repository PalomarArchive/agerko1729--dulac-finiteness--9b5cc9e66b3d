module

public import Dulac.Summability.Compare
public import Dulac.Node.Uniqueness

@[expose] public section

/-!
# Comparison of sectorial normalizers

Nested wedges allow comparison even if the integration rays
and the exponential weights used to obtain the solutions differ.
-/

noncomputable section

open Filter Topology

namespace Dulac.Node.Data

open Summability

variable {D D' : Data}

structure Refines (D D' : Data) : Prop where
  rank : D.A.k = D'.A.k
  slope : D'.A.a ≤ D.A.a
  boundary : D'.A.L ≤ D.A.L
  scalar : D.a = D'.a
  low : D.E.f = D'.E.f
  high : ∀ j, (D.b j).f = (D'.b j).f

theorem Refines.subset (h : D.Refines D') : D.A.common ⊆ D'.A.common :=
  Domain.common_subset h.rank h.slope h.boundary

def coeff (D : Data) (n : ℕ) := (D.solution n).value

theorem norm_coeff (D : Data) (n : ℕ) {x : ℂ} (hx : x ∈ D.A.common) : ‖D.coeff n x‖ ≤ 2 :=
  ((D.solution n).norm_value hx).trans (D.cost_solution n)

theorem trace_coeff (D : Data) (n : ℕ) : Tendsto (D.coeff n) (𝓝[D.A.common] 0) (𝓝 (seed n)) := by
  rw [← D.solution_trace n]
  exact (D.solution n).trace

theorem rhs_sub (D : Data) (p q : ℕ → ℂ) (n : ℕ) (x : ℂ) :
    D.rhs (fun i => p i - q i) n x = D.rhs p n x - D.rhs q n x := by
  simp only [rhs, force, feed, mul_sub, Finset.sum_sub_distrib]
  ring

theorem Refines.equation (h : D.Refines D') {x : ℂ} (hx : x ∈ D.A.common) (n : ℕ) :
    D.A.op (D.eigen n) (D'.coeff n) x = D.rhs (fun i => D'.coeff i x) n x := by
  have he : D.weights x = D'.weights x := funext fun j => congrFun (h.high j) x
  simp only [eigen, Domain.op, rhs, h.rank, h.scalar, h.low, he]
  exact D'.solution_eq n (h.subset hx)

theorem Refines.agree (h : D.Refines D') {x : ℂ} (hx : x ∈ D.A.common) (n : ℕ) :
    D.coeff n x = D'.coeff n x := by
  let f := fun n => D.coeff n - D'.coeff n
  have ha (n) : DifferentiableOn ℂ (D.coeff n) D.A.common := (D.solution n).diff
  have hb (n) : DifferentiableOn ℂ (D'.coeff n) D.A.common := (D'.solution n).diff.mono h.subset
  have hd (n) : DifferentiableOn ℂ (f n) D.A.common := (ha n).sub (hb n)
  have ht : Tendsto (f 1) (𝓝[D.A.common] 0) (𝓝 0) := by
    have hh := (D.trace_coeff 1).sub ((D'.trace_coeff 1).mono_left (nhdsWithin_mono _ h.subset))
    rw [sub_self] at hh
    exact hh
  have he (n) (x) (hx : x ∈ D.A.common) :
      D.A.op (D.eigen n) (f n) x = D.rhs (fun i => f i x) n x := by
    have hy := D.A.isOpen_common.mem_nhds hx
    simp only [f, Pi.sub_apply, D.rhs_sub]
    have hz : D.A.op (D.eigen n) (D.coeff n) x = D.rhs (fun i => D.coeff i x) n x := D.solution_eq n hx
    rw [← h.equation hx n, ← hz]
    simp only [Domain.op, Pi.sub_apply, deriv_sub ((ha n).differentiableAt hy) ((hb n).differentiableAt hy)]
    ring
  have hu (n) (x) (hx : x ∈ D.A.common) : ‖f n x‖ ≤ 2 + 2 :=
    (norm_sub_le _ _).trans (add_le_add (D.norm_coeff n hx) (D'.norm_coeff n (h.subset hx)))
  exact sub_eq_zero.mp (D.vanish hd ht he hu n x hx)

end Dulac.Node.Data
