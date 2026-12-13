module

public import Dulac.Scales.Compare
public import Mathlib.Order.Fin.Basic

@[expose] public section

/-! # Inserting one divergent action in a separated family -/

namespace Dulac.Scales

open Dulac.Algebra Dulac.ReturnMap Filter
open scoped Topology NNReal

noncomputable section

variable {G H : Graph} {f g : Germ}

def Exps (G : Graph) (f : Germ) := ∀ c : ℝ, Rep G (fun t => Real.exp (c*f t))

theorem Exps.carry (h : Exps G f) (k : Extends G H) : Exps H f := fun c => k.rep (h c)

theorem Exps.add (h : Exps G f) (k : Exps G g) : Exps G (f+g) := fun c =>
  ((h c).mul (k c)).congr (.of_forall fun t => by simp [mul_add,Real.exp_add])

theorem Exps.scale (h : Exps G f) (c : ℝ) : Exps G (fun t => c*f t) := fun b =>
  (h (b*c)).congr (.of_forall fun t => by simp [mul_assoc])

theorem Exps.neg (h : Exps G f) : Exps G (-f) := fun b =>
  (h (-b)).congr (.of_forall fun t => by simp)

theorem Reg.exps (h : Reg G f) : Exps G f := fun c => ((Reg.const G c).mul h).exp.rep

theorem Graph.single (G : Graph) (i : Fin G.n) (c : ℝ≥0) (t : ℝ) :
    G.pow (Pi.single i c) t = Real.exp (-((c : ℝ) * G.L i t)) := by
  simp [Graph.pow,Graph.y,power_eq,sumLog,coeff,Pi.single_apply,apply_ite]

theorem Graph.exps (G : Graph) (i : Fin G.n) : Exps G (G.L i) := by
  intro c
  by_cases hc : c ≤ 0
  · let d : ℝ≥0 := ⟨-c,neg_nonneg.mpr hc⟩
    refine (Reg.power G (Pi.single i d)).rep.congr (.of_forall fun t => ?_)
    rw [G.single]
    change Real.exp (-(-c * _)) = _
    simp
  · let d : ℝ≥0 := ⟨c,le_of_not_ge hc⟩
    refine (Rep.inv_power G (Pi.single i d)).congr (.of_forall fun t => ?_)
    rw [Pi.inv_apply,G.single,Real.exp_neg,inv_inv]
    rfl

variable {p : Fin (G.n+1)}

structure Between (G : Graph) (p : Fin (G.n+1)) (f : Germ) : Prop where
  top : Diverges f
  before : ∀ i, i.val < p.val → Ratio (G.L i) f 0
  after : ∀ i, p.val ≤ i.val → Ratio f (G.L i) 0

theorem Between.ordered (h : Between G p f) : Ordered (p.insertNth f G.L) := by
  constructor
  · intro i
    cases i using p.succAboveCases with
    | x => simpa using h.top
    | p j => simpa using G.ordered.top j
  · intro i j hij
    cases i using p.succAboveCases <;> cases j using p.succAboveCases
    · exact (lt_irrefl _ hij).elim
    · simpa using h.after _ ((Fin.lt_succAbove_iff_le_castSucc _ _).mp hij)
    · simpa using h.before _ ((Fin.succAbove_lt_iff_castSucc_lt _ _).mp hij)
    · simpa using G.ordered.slow ((Fin.strictMono_succAbove _).lt_iff_lt.mp hij)

@[reducible] def Between.graph (h : Between G p f) : Graph := ⟨G.n+1,p.insertNth f G.L,h.ordered⟩

theorem Between.refine (h : Between G p f) : Extends G h.graph := by
  refine ⟨fun i => Pi.single (p.succAbove i) 1, fun i => ⟨p.succAbove i, by simp⟩,?_⟩
  intro i t
  change G.L i t = mass (Pi.single (p.succAbove i) 1)
    (fun j => (p.insertNth f G.L : Fin (G.n+1) → Germ) j t)
  simp [mass,Pi.single_apply,apply_ite]

theorem Between.achieve (h : Between G p f) (hG : Anchored G) (hf : Rep G f) :
    Achieves G (fun H => Exps H f) := by
  have he : h.graph.L p = f := by simp
  have hex := h.graph.exps p
  rw [he] at hex
  refine ⟨h.graph,h.refine,?_,hex⟩
  change ∀ i : Fin (G.n+1), i.val ≠ 0 → ∃ A, Anchor h.graph (h.graph.L i) A
  intro i hi
  cases i using p.succAboveCases with
  | x => rw [he]; exact ⟨f,h.refine.rep hf,hex,Ratio.refl h.top⟩
  | p j =>
    have hj : j.val ≠ 0 := by
      intro h₀
      by_cases hb : j.castSucc < p
      · rw [Fin.succAbove_of_castSucc_lt _ _ hb] at hi
        exact hi h₀
      · have ha := hf.faster h.top j h₀
        have hb' := h.after j (show p.val ≤ j.val from le_of_not_gt hb)
        have hc : Ratio f f 0 := by simpa using hb'.trans ha (G.ordered.top j)
        exact zero_ne_one (tendsto_nhds_unique hc (Ratio.refl h.top))
    obtain ⟨A,hA⟩ := hG _ hj
    have he' : h.graph.L (p.succAbove j) = G.L j := by simp
    rw [he']
    exact ⟨A,hA.carry h.refine (G.ordered.top _) (Ratio.refl (G.ordered.top _))⟩

end
end Dulac.Scales
