module

public import Dulac.Scales.Logs
public import Dulac.Algebra.Divide
public import Dulac.Algebra.Calculus
public import Dulac.ReturnMap.Displacement

@[expose] public section

/-! # Localized chamber functions on a separated graph -/

namespace Dulac.Scales

open Dulac.Algebra Dulac.ReturnMap Filter Function
open scoped Topology

noncomputable section

variable {G : Graph} {f g : Germ}

def Graph.pow (G : Graph) (a : Exponent G.n) (t : ℝ) := monomial (G.y t) a

theorem Graph.pow_pos (G : Graph) (a : Exponent G.n) (t : ℝ) : 0 < G.pow a t :=
  monomial_pos (G.pos t) a

@[simp] theorem Graph.pow_zero (G : Graph) (t : ℝ) : G.pow 0 t = 1 := by simp [pow, monomial]

theorem Graph.pow_add (G : Graph) (a b : Exponent G.n) (t : ℝ) :
    G.pow (a+b) t = G.pow a t * G.pow b t := monomial_add (G.pos t) a b

/-- The chamber representative need only be real on the physical graph. -/
def Reg (G : Graph) (f : Germ) : Prop :=
  ∃ U : Point G.n → ℂ, InChamber U ∧ ∀ᶠ t in right, U (G.y t) = f t

def Rep (G : Graph) (f : Germ) : Prop := ∃ a, Reg G (G.pow a * f)

theorem Reg.congr (h : Reg G f) (he : f =ᶠ[right] g) : Reg G g := by
  obtain ⟨U,hU,hu⟩ := h
  exact ⟨U,hU,(hu.and he).mono fun _ h => h.1.trans (congrArg Complex.ofReal h.2)⟩

theorem Rep.congr (h : Rep G f) (he : f =ᶠ[right] g) : Rep G g := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,ha.congr (EventuallyEq.rfl.mul he)⟩

theorem Reg.rep (h : Reg G f) : Rep G f :=
  ⟨0,h.congr (.of_forall fun t => by simp)⟩

theorem Reg.const (G : Graph) (a : ℝ) : Reg G (fun _ => a) :=
  ⟨_,InChamber.const a,.of_forall fun _ => rfl⟩

theorem Reg.power (G : Graph) (a : Exponent G.n) : Reg G (G.pow a) :=
  ⟨_,InChamber.power a,.of_forall fun _ => rfl⟩

theorem Reg.mul (h : Reg G f) (k : Reg G g) : Reg G (f*g) := by
  obtain ⟨U,hU,hu⟩ := h
  obtain ⟨V,hV,hv⟩ := k
  refine ⟨_,hU.mul hV,?_⟩
  filter_upwards [hu,hv] with t he hf
  simp [he,hf]

theorem Reg.add (h : Reg G f) (k : Reg G g) : Reg G (f+g) := by
  obtain ⟨U,hU,hu⟩ := h
  obtain ⟨V,hV,hv⟩ := k
  refine ⟨_,hU.add hV,?_⟩
  filter_upwards [hu,hv] with t he hf
  simp [he,hf]

theorem Reg.neg (h : Reg G f) : Reg G (-f) :=
  ((Reg.const G (-1)).mul h).congr (.of_forall fun t => by simp)

theorem Rep.mul (h : Rep G f) (k : Rep G g) : Rep G (f*g) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  refine ⟨a+b,(ha.mul hb).congr (.of_forall fun t => ?_)⟩
  simp only [Pi.mul_apply,Graph.pow_add]
  ring

theorem Rep.add (h : Rep G f) (k : Rep G g) : Rep G (f+g) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  refine ⟨a+b,((ha.mul (Reg.power G b)).add (hb.mul (Reg.power G a))).congr (.of_forall fun t => ?_)⟩
  simp only [Pi.mul_apply,Pi.add_apply,Graph.pow_add]
  ring

theorem Rep.const_mul (h : Rep G f) (c : ℝ) : Rep G (fun t => c * f t) := (Reg.const G c).rep.mul h

theorem Rep.neg (h : Rep G f) : Rep G (-f) :=
  (h.const_mul (-1)).congr (.of_forall fun t => by simp)

theorem Rep.sub (h : Rep G f) (k : Rep G g) : Rep G (f-g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem Rep.inv_power (G : Graph) (a : Exponent G.n) : Rep G (G.pow a)⁻¹ :=
  ⟨a,(Reg.const G 1).congr (.of_forall fun t => (mul_inv_cancel₀ (G.pow_pos a t).ne').symm)⟩

theorem Rep.displacement {W : Germ} (h : Rep G (W-id)) : ChamberRepresentation W := by
  obtain ⟨a,U,hU,he⟩ := h
  refine ⟨_,G.y,a,U,G.tendsto,G.separated,hU,?_⟩
  filter_upwards [he] with t ht
  simpa only [Pi.mul_apply,Pi.sub_apply,id_eq,Graph.pow,mul_comm] using ht

theorem constant {U : Point G.n → ℂ} (h : InChamber U)
    (he : ∀ᶠ t in right, U (G.y t) = (f t : ℂ)) {c : ℝ} (hf : Tendsto f right (𝓝 c)) :
    h.expansion 0 = (c : ℂ) :=
  tendsto_nhds_unique ((h.tendsto_constant.comp G.tendsto).congr' he)
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hf)

theorem Reg.exp (h : Reg G f) : Reg G (Real.exp ∘ f) := by
  obtain ⟨U,hU,he⟩ := h
  refine ⟨_,hU.exp,?_⟩
  filter_upwards [he] with t ht
  simp [ht,Complex.ofReal_exp]

theorem Reg.log {c : ℝ} (h : Reg G f) (hf : Tendsto f right (𝓝 c)) (hc : 0 < c) :
    Reg G (Real.log ∘ f) := by
  obtain ⟨U,hU,he⟩ := h
  have hs : hU.expansion 0 ∈ Complex.slitPlane := by rw [constant hU he hf]; exact Or.inl hc
  refine ⟨_,hU.log hs,?_⟩
  filter_upwards [he,hf.eventually (lt_mem_nhds hc)] with t ht hp
  simpa [ht] using (Complex.ofReal_log hp.le).symm

theorem Reg.rpow {c : ℝ} (h : Reg G f) (hf : Tendsto f right (𝓝 c)) (hc : 0 < c) (a : ℝ) :
    Reg G (fun t => f t ^ a) :=
  ((h.log hf hc).mul (Reg.const G a)).exp.congr
    ((hf.eventually (lt_mem_nhds hc)).mono fun _ ht => (Real.rpow_def_of_pos ht a).symm)

end
end Dulac.Scales
