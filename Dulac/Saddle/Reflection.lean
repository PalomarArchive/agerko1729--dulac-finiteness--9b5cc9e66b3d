module

public import Dulac.Saddle.Coordinates

@[expose] public section

/-! # The four oriented sectors of a single analytic saddle chart -/

noncomputable section

open Set Filter Topology

namespace Dulac.Saddle
open Axis

lemma sign_norm {a : ℝ} (ha : a^2 = 1) : |a| = 1 := by
  nlinarith [sq_abs a,abs_nonneg a]

def reflectMap (a b : ℝ) : Point →L[ℝ] Point :=
  (a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (b • ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp] lemma reflectMap_apply (a b : ℝ) (p : Point) : reflectMap a b p = (a*p.1,b*p.2) := rfl

lemma reflect_involutive {a b : ℝ} (ha : a^2 = 1) (hb : b^2 = 1) (p : Point) :
    reflectMap a b (reflectMap a b p) = p := by
  simp [←mul_assoc,←pow_two,ha,hb]

lemma reflect_norm {a b : ℝ} (ha : a^2 = 1) (hb : b^2 = 1) (p : Point) :
    ‖reflectMap a b p‖ = ‖p‖ := by
  simp [Prod.norm_def,Real.norm_eq_abs,sign_norm ha,sign_norm hb]

namespace Prepared

variable (h : Prepared) (a b : ℝ) (ha : a^2 = 1) (hb : b^2 = 1)

def reflect : Prepared where
  c i := h.c i * a^(i.1+1) * b^(i.2+1)
  δ := h.δ
  pos := h.pos
  small := h.small
  converges := by
    have he : majorant (fun i ↦ h.c i * a^(i.1+1) * b^(i.2+1)) h.δ = majorant h.c h.δ := by
      funext i
      simp [majorant,abs_mul,abs_pow,sign_norm ha,sign_norm hb]
    rw [he]
    exact h.converges

lemma reflected_perturb (x y : ℝ) :
    (h.reflect a b ha hb).perturb x y = h.perturb (a*x) (b*y) := by
  apply tsum_congr
  intro i
  change h.c i * a^(i.1+1) * b^(i.2+1) * x^(i.1+1) * y^(i.2+1) =
    h.c i * (a*x)^(i.1+1) * (b*y)^(i.2+1)
  rw [mul_pow,mul_pow]
  ring

lemma reflected_model (ρ : ℝ) (p : Point) :
    reflectMap a b ((h.reflect a b ha hb).model ρ p) = h.model ρ (reflectMap a b p) := by
  simp only [model,reflectMap_apply,reflected_perturb]
  congr 1
  ring

end Prepared

namespace Coordinates

variable {X : Point → Point} {o : Point} {ρ : ℝ} {U : Set Point}
  (C : Coordinates X o ρ U) (a b : ℝ) (ha : a^2 = 1) (hb : b^2 = 1)

def reflect : Coordinates X o ρ U := by
  let L := reflectMap a b
  have hh (p : Point) (hp : ‖p‖ ≤ 2) : ‖L p‖ ≤ 2 := (reflect_norm ha hb p).trans_le hp
  have hi (p : Point) : L (L p) = p := reflect_involutive ha hb p
  exact {
    lift := C.lift ∘ L, coord := L ∘ C.coord, speed := C.speed ∘ L
    data := C.data.reflect a b ha hb
    ratio_pos := C.ratio_pos
    small := by
      intro p hp
      rw [Prepared.reflected_perturb]
      exact C.small _ (hh p hp)
    origin := by simp [C.origin]
    left := by filter_upwards [C.left] with p hp; simp only [Function.comp_apply,hi,hp]
    right := by intro p hp; simp only [Function.comp_apply,C.right _ (hh p hp),hi]
    mem := fun p hp ↦ C.mem _ (hh p hp)
    analytic := by
      intro p hp
      obtain ⟨hl,hc,hs⟩ := C.analytic _ (hh p hp)
      exact ⟨hl.comp (L.analyticAt p),(L.analyticAt _).comp hc,hs.comp (L.analyticAt p)⟩
    pos := fun p hp ↦ C.pos _ (hh p hp)
    model := by
      intro p hp
      have hd := (C.analytic _ (hh p hp)).1.differentiableAt.hasFDerivAt.comp p L.hasFDerivAt
      have he : L ((C.data.reflect a b ha hb).model ρ p) = C.data.model ρ (L p) :=
        C.data.reflected_model a b ha hb ρ p
      rw [hd.fderiv,ContinuousLinearMap.comp_apply,map_smul L,he]
      exact C.model _ (hh p hp) }

@[simp] lemma reflect_lift (p : Point) :
    (C.reflect a b ha hb).lift p = C.lift (a*p.1,b*p.2) := rfl

@[simp] lemma reflect_coord (p : Point) :
    (C.reflect a b ha hb).coord p = (a*(C.coord p).1,b*(C.coord p).2) := rfl

end Coordinates

end Dulac.Saddle
