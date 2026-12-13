module

public import Dulac.Saddle.FinitePreparation
public import Dulac.Periodic.Approx

@[expose] public section

/-!
# The remainder after the first nonzero resonance

Truncating the compatible blocks at twice the rank supplies
all scalar terms needed for Laurent division. Preservation of
the first component fixes the speed.
-/

namespace Dulac.Saddle.Finite.Rational

open Filter Axis
open scoped Topology

noncomputable section

theorem first_remainder {F : Point → Point} (ρ : Rational) {c : ℕ → ℝ}
    (hX : ∀ᶠ p in 𝓝 0, (F p).1 = p.1)
    (hc : ∀ M : ℕ, Nonempty (Block F ρ.val (ρ.retained c M) (ρ.p*(M+1)) (ρ.q*(M+1))))
    (hn : ∃ i, c i ≠ 0) :
    ∃ (C : Change) (k : ℕ) (b : ℝ → ℝ) (f : Point → ℝ),
      0 < k ∧ AnalyticAt ℝ b 0 ∧ b 0 ≠ 0 ∧ AnalyticAt ℝ f 0 ∧ ∀ᶠ z in 𝓝 0,
        C.push F z = (z.1,z.2*(-ρ.val + term ρ.p ρ.q z ^ k *
          (b (term ρ.p ρ.q z) + term ρ.p ρ.q z ^ (k+1) * f z))) := by
  classical
  let i := Nat.find hn
  let k := i+1
  let M := i+(k+1)
  let b (w : ℝ) := ∑ j ∈ Finset.range (k+1), c (i+j) * w^j
  obtain ⟨B⟩ := hc M
  have hb : AnalyticAt ℝ b 0 :=
    Finset.analyticAt_fun_sum _ (fun j _ => analyticAt_const.mul (analyticAt_id.pow j))
  have hb₀ : b 0 ≠ 0 := by
    unfold b
    rw [Finset.sum_range_succ']
    simpa using Nat.find_spec hn
  have he (z : Point) : ρ.retained c M z = term ρ.p ρ.q z ^ k * b (term ρ.p ρ.q z) := by
    unfold retained M b
    rw [Finset.sum_range_add,Finset.sum_eq_zero,zero_add,Finset.mul_sum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [show i+j+1 = k+j by omega,pow_add]
      ring
    · intro j hj
      rw [not_ne_iff.mp (Nat.find_min hn (Finset.mem_range.mp hj)),zero_mul]
  refine ⟨B.C,k,b,B.r,by omega,hb,hb₀,B.hr,?_⟩
  filter_upwards [B.eqn,B.C.tendsto_inv.eventually (Periodic.speed B hX),B.C.right] with z hz hu hr
  rw [hr] at hu
  rw [hz,hu,one_smul,velocity,slope,he,ρ.term_mul]
  have heq : term ρ.p ρ.q z^(M+1) = term ρ.p ρ.q z^k * term ρ.p ρ.q z^(k+1) := by
    rw [← pow_add,show M+1 = k+(k+1) by omega]
  rw [heq]
  congr 1
  ring

end
end Dulac.Saddle.Finite.Rational
