module

public import Dulac.Recovery.Injectivity

@[expose] public section

/-!
# Restriction, coefficient maps and enlargement of grids

These three operations commute with recovery. The same construction also
gives the functoriality needed when coefficients are functions.
-/

noncomputable section

namespace Dulac.Recovery.Ser

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {G H : Grid} {d e : Core} (A : E →L[ℂ] F) (hG : G.points ⊆ H.points)

def polyMap : Poly G E →ₗ[ℂ] Poly H F :=
  ((Finsupp.mapRange.linearMap A.toLinearMap).comp (Poly G E).subtype).codRestrict _ fun p ↦ by
    intro x hx
    apply hG
    apply p.property
    apply Finsupp.mem_support_iff.mpr
    intro he
    have hn : A (p.val x) ≠ 0 := Finsupp.mem_support_iff.mp hx
    exact hn (by rw [he,map_zero])

private lemma eval_map (T : ℂ) (p : ℝ →₀ E) :
    eval T (Finsupp.mapRange.linearMap A.toLinearMap p) = A (eval T p) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single a v =>
    change eval T (Finsupp.mapRange A A.map_zero (Finsupp.single a v)) = _
    rw [Finsupp.mapRange_single,eval_single,eval_single,map_smul]

private lemma polyMap_bound (he : e.domain ⊆ d.domain) (p : Poly G E) :
    ‖fromPoly H e F (polyMap A hG p)‖ ≤ ‖A‖ * ‖fromPoly G d E p‖ := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro T
  change ‖eval T.val (Finsupp.mapRange.linearMap A.toLinearMap p.val)‖ ≤ _
  rw [eval_map]
  exact A.le_opNorm_of_le (norm_poly_le p _ (he T.property))

variable [CompleteSpace F] (he : e.domain ⊆ d.domain)

/-- Apply a continuous linear map to all values, then shrink the core and
enlarge the grid. -/
def transport (_he : e.domain ⊆ d.domain) : Ser G d E →L[ℂ] Ser H e F :=
  ((fromPoly H e F).comp (polyMap A hG)).extendOfNorm (fromPoly G d E)

private lemma transport_fromPoly (p : Poly G E) :
    transport A hG he (fromPoly G d E p) = fromPoly H e F (polyMap A hG p) :=
  LinearMap.extendOfNorm_eq (dense G d E) ⟨_, polyMap_bound A hG he⟩ p

theorem norm_transport (f : Ser G d E) : ‖transport A hG he f‖ ≤ ‖A‖ * ‖f‖ :=
  LinearMap.norm_extendOfNorm_apply_le (dense G d E) _ (polyMap_bound A hG he) f

theorem point_transport (T : e.domain) (f : Ser G d E) :
    point H e F T (transport A hG he f) = A (point G d E ⟨T.val,he T.property⟩ f) := by
  refine (dense G d E).induction_on f (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro p
  rw [transport_fromPoly,point_fromPoly,point_fromPoly]
  exact eval_map A T.val p.val

variable [CompleteSpace E]

theorem coeff_transport (a : ℝ) (f : Ser G d E) :
    coeff H e F a (transport A hG he f) = A (coeff G d E a f) := by
  refine (dense G d E).induction_on f (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro p
  rw [transport_fromPoly,coeff_fromPoly,coeff_fromPoly]
  rfl

/-- Shrinking the core loses no information. -/
theorem transport_injective (hA : Function.Injective A) :
    Function.Injective (transport A hG he) := by
  intro f g h
  apply coeff_ext
  intro a _
  apply hA
  rw [← coeff_transport A hG he, ← coeff_transport A hG he, h]

end Dulac.Recovery.Ser
