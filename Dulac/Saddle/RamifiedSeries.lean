module

public import Dulac.Summability.Sum
public import Dulac.Saddle.RadialPrimitive

@[expose] public section

/-! # Ramification of a directional family by an integer power -/

noncomputable section

open Set Filter Topology

namespace Dulac.Summability

variable {m : ℕ} (hm : 0 < m)

def Domain.ramify (A : Domain) : Domain :=
  { A with k := m*A.k, rank := Nat.mul_pos hm A.rank }

lemma Domain.power_common (A : Domain) {z : ℂ} (hz : z ∈ (A.ramify hm).common) :
    z^m ∈ A.common := by
  simpa only [common,Set.mem_ofPred_eq,coord,ramify,pow_mul] using hz

lemma Domain.power_dom (A : Domain) {z : ℂ} {l : ℕ} (hz : z ∈ (A.ramify hm).dom l) :
    z^m ∈ A.dom l := by
  rcases hz with h | h
  · exact Or.inl (A.power_common hm h)
  · right
    simpa only [disk,Set.mem_ofPred_eq,ramify,pow_mul,norm_pow] using h

lemma Domain.within_unit (A : Domain) {z : ℂ} {l : ℕ} (hz : z ∈ A.dom l) : ‖z‖ ≤ 1 :=
  A.radius_le hz zero_le_one (by simpa using A.large)

variable {A : Domain} {r : ℝ}

def Piece.ramify {l : ℕ} (f : Piece (A.dom l)) (n : ℕ) : Piece ((A.ramify hm).dom l) where
  f z := z^n * f.f (z^m)
  diff := (differentiableOn_id.pow _).mul (f.diff.comp (differentiableOn_id.pow _)
    (fun _ hz ↦ A.power_dom hm hz))
  bound := f.bound
  norm_le z hz := by
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      ((A.ramify hm).within_unit hz))).trans (f.norm_le _ (A.power_dom hm hz))

def Family.ramify (p : Family A r) (n : ℕ) : Family (A.ramify hm) r where
  grows := p.grows
  term l := (p.term l).ramify hm n
  summable := p.summable

lemma Family.cost_ramify (p : Family A r) (n : ℕ) : (p.ramify hm n).cost = p.cost := rfl

lemma Family.value_ramify (p : Family A r) (n : ℕ) (z : ℂ) :
    (p.ramify hm n).value z = z^n*p.value (z^m) := tsum_mul_left

end Dulac.Summability
