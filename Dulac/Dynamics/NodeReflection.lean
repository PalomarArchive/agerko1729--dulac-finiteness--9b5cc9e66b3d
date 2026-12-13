module

public import Dulac.Dynamics.NodeSector
public import Dulac.Saddle.Reflection

@[expose] public section

/-!
# Reflections of the prepared saddle-node

Under a sign change in the first coordinate, its parity determines
the new speed and the sign of the strong coefficient. The degree
bound for the polynomial is unchanged.
-/

namespace Dulac.SaddleNode

open Set Function Filter Surface
open scoped Topology

noncomputable section

variable {X : Plane → Plane} {w B : Plane → ℝ} {k : ℕ} {P : Polynomial ℝ}

def Rectangles : Prop :=
  ∀ {k : ℕ} {P : Polynomial ℝ} {B : Plane → ℝ}, 0 < k → P.natDegree ≤ k →
    P.eval 0 < 0 → AnalyticAt ℝ B 0 → Nonempty (Passage k P B)

structure Frame where
  first : Bool
  second : Bool
  deriving Fintype

namespace Frame

variable (D : Frame)

def a : ℝ := if D.first then 1 else -1
def b : ℝ := if D.second then 1 else -1

theorem a_sq : D.a^2 = 1 := by simp only [a]; split <;> norm_num
theorem b_sq : D.b^2 = 1 := by simp only [b]; split <;> norm_num

theorem ak_sq (k : ℕ) : (D.a^k)^2 = 1 := by rw [← pow_mul,mul_comm, pow_mul,D.a_sq,one_pow]

def turn : Plane ≃L[ℝ] Plane :=
  .equivOfInverse (Saddle.reflectMap D.a D.b) (Saddle.reflectMap D.a D.b)
    (Saddle.reflect_involutive D.a_sq D.b_sq) (Saddle.reflect_involutive D.a_sq D.b_sq)

theorem turn_apply (p : Plane) : D.turn p = (D.a*p.1,D.b*p.2) := rfl

def field (X : Plane → Plane) := D.turn ∘ X ∘ D.turn.symm
def rate (k : ℕ) (w : Plane → ℝ) := fun p => D.a^k * w (D.turn p)
def coeff (k : ℕ) (P : Polynomial ℝ) :=
  Polynomial.C (D.a^k) * P.comp (Polynomial.C D.a * Polynomial.X)
def rest (B : Plane → ℝ) := fun p => D.a * D.b * B (D.turn p)

theorem coeff_eval (k : ℕ) (P : Polynomial ℝ) (x : ℝ) :
    (D.coeff k P).eval x = D.a^k * P.eval (D.a * x) := by
  simp [coeff,Polynomial.eval_comp]

theorem degree (k : ℕ) (P : Polynomial ℝ) : (D.coeff k P).natDegree ≤ P.natDegree := by
  refine (Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_comp_le.trans ?_)
  have h := (Polynomial.natDegree_C_mul_le D.a Polynomial.X).trans Polynomial.natDegree_X_le
  simpa using Nat.mul_le_mul_left P.natDegree h

theorem model {p : Plane} (h : Models X w k P B (D.turn p)) :
    Models (D.field X) (D.rate k w) k (D.coeff k P) (D.rest B) p := by
  refine ⟨continuousAt_const.mul (h.1.comp D.turn.continuous.continuousAt),?_⟩
  change D.turn (X (D.turn p)) = _
  rw [h.2,map_smul]
  simp only [turn_apply,rate,rest,preparedField,coeff_eval]
  apply Prod.ext
  · change w (D.a*p.1,D.b*p.2) * (D.a * (D.a*p.1)^(k+1)) = D.a^k * w _ * p.1^(k+1)
    rw [mul_pow,pow_succ D.a]
    linear_combination w (D.a*p.1,D.b*p.2) * D.a^k * p.1^(k+1) * D.a_sq
  · change w (D.a*p.1,D.b*p.2) * (D.b * (P.eval (D.a*p.1) * (D.b*p.2) +
      (D.a*p.1)^(k+1)*B (D.a*p.1,D.b*p.2))) =
      D.a^k * w _ * (D.a^k * P.eval (D.a*p.1) * p.2 + p.1^(k+1)*(D.a*D.b*B _))
    rw [mul_pow,pow_succ D.a]
    linear_combination w (D.a*p.1,D.b*p.2) * P.eval (D.a*p.1) * p.2 * (D.b_sq - D.ak_sq k)

theorem strong_neg (hw : w 0 * P.eval 0 < 0) (hp : 0 < D.a^k * w 0) :
    (D.coeff k P).eval 0 < 0 := by
  rw [coeff_eval,mul_zero]
  apply neg_of_mul_neg_right _ hp.le
  rwa [mul_mul_mul_comm,← pow_two,D.ak_sq,one_mul]

theorem rectangle (hrect : Rectangles) (hX : AnalyticAt ℝ X 0)
    (hm : ∀ᶠ p in 𝓝 0, Models X w k P B p)
    (hw : w 0 * P.eval 0 < 0) (hk : 0 < k) (hP : P.natDegree ≤ k)
    (hB : AnalyticAt ℝ B 0) (hp : 0 < D.a^k * w 0) :
    ∃ S : Passage k (D.coeff k P) (D.rest B), Nonempty (Window (D.field X) (D.rate k w) S) := by
  have hrest : AnalyticAt ℝ (D.rest B) 0 :=
    analyticAt_const.mul (hB.comp_of_eq (D.turn.analyticAt _) (map_zero _))
  obtain ⟨S⟩ := hrect hk ((D.degree k P).trans hP) (D.strong_neg hw hp) hrest
  refine ⟨S,S.window ?_ ?_ ?_⟩
  · exact (D.turn.analyticAt _).comp (hX.comp_of_eq (D.turn.symm.analyticAt _) (map_zero _))
  · have ht : Tendsto D.turn (𝓝 0) (𝓝 0) := by simpa using D.turn.continuous.tendsto 0
    exact (ht.eventually hm).mono fun _ h => D.model h
  · simpa [rate] using hp.ne'

theorem choose_signs {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ D : Frame, 0 < D.a*x ∧ 0 < D.b*y := by
  rcases hx.lt_or_gt with hx | hx <;> rcases hy.lt_or_gt with hy | hy
  · exact ⟨⟨false,false⟩,by simpa [a],by simpa [b]⟩
  · exact ⟨⟨false,true⟩,by simpa [a],by simpa [b]⟩
  · exact ⟨⟨true,false⟩,by simpa [a],by simpa [b]⟩
  · exact ⟨⟨true,true⟩,by simpa [a],by simpa [b]⟩

theorem expanding {x : ℝ} (hx : 0 < D.a*x) (hw : 0 < w 0 * x^k) : 0 < D.a^k * w 0 := by
  apply pos_of_mul_pos_left _ (pow_pos hx k).le
  rwa [mul_pow,mul_mul_mul_comm,← pow_two,D.ak_sq,one_mul]

end Frame
end
end Dulac.SaddleNode
