module

public import Dulac.Saddle.RamifiedSeries
public import Dulac.Saddle.ResonantValue
public import Dulac.Summability.Axis

@[expose] public section

/-! # Directional representatives of the traces on the incoming and outgoing gates -/

noncomputable section

open Filter Topology Set Dulac.Summability

namespace Dulac.Saddle.Resonance

def gate (i : Bool) (x : ℝ) : Axis.Point := if i then (x,1) else (1,x)

def Problem.degree (P : Problem) (i : Bool) := if i then P.ρ.p else P.ρ.q

lemma Problem.degree_pos (P : Problem) (i : Bool) : 0 < P.degree i := by
  cases i
  · exact P.ρ.qp
  · exact P.ρ.pp

lemma Problem.w_gate (P : Problem) (i : Bool) (x : ℝ) :
    P.w (gate i x) = x^(P.degree i) := by
  cases i <;> simp [w,Channel.base,Finite.term,gate,degree]

namespace Solver
variable {P : Problem} (S : Solver P) (i : Bool)

def traces (j : Path) :=
  (S.node j).correction.ramify (P.degree_pos i) (if i then (S.node j).i.x else (S.node j).i.y)

lemma traces_summable : Summable (fun j ↦ (S.traces i j).cost) := S.summable_correction

def trace := Family.seriesSum (S.traces i) (S.traces_summable i) S.grows

lemma value_trace {x : ℝ} (hx : (x:ℂ) ∈ (S.A.ramify (P.degree_pos i)).common) :
    (S.trace i).value x = S.value (gate i x) := by
  rw [trace,Family.value_seriesSum _ _ _ hx]
  apply tsum_congr
  intro j
  rw [traces,Family.value_ramify,State.out,Problem.w_gate,Complex.ofReal_pow]
  cases i <;> simp [Channel.mon,Finite.term,gate]

def restriction (x : Algebra.Point 1) := S.value (gate i (x 0))

/-- The slope of the auxiliary inverse may vary with the direction. The
overlap theorem identifies the trace germs of all these inverses. -/
theorem inChamber : Algebra.InChamber (S.restriction i) := by
  have hk := Nat.mul_pos (P.degree_pos i) P.rank
  refine ⟨chart _ hk,Family.chamber hk fun d hd ↦ ?_⟩
  obtain ⟨a,ha,hs,hr⟩ := exists_slope hk hd
  obtain ⟨T,ht⟩ := P.exists_solver ha hs
  let A := T.A.ramify (P.degree_pos i)
  have ho : A.k = P.degree i * P.k := congrArg (P.degree i * ·) T.order
  refine ⟨A,T.r,T.trace i,ho,hr A ho ht,?_⟩
  filter_upwards [A.eventually_orthant,((T.overlap S).A.ramify (P.degree_pos i)).eventually_orthant] with x hx hw
  change (T.trace i).value (x 0) = S.value (gate i (x 0))
  rw [T.value_trace i hx]
  apply T.value_eq S
  rw [Problem.w_gate,Complex.ofReal_pow]
  exact (T.overlap S).A.power_common (P.degree_pos i) hw

end Solver
end Dulac.Saddle.Resonance
