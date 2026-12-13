module

public import Dulac.SaddleNode.Action
public import Mathlib.Analysis.Analytic.Polynomial
public import Dulac.SaddleNode.Levels

@[expose] public section

/-! # Exponentially small first integral from the lateral normalizer -/

open Filter Set Function Dulac.Saddle Dulac.Saddle.Axis
open scoped Topology ContDiff

noncomputable section
namespace Dulac.SaddleNode

variable {F : Point → Point} {l : ℝ}

open ReturnMap
variable {k : ℕ} {P : Polynomial ℝ} {B : Point → ℝ}

structure Primitive (k : ℕ) (P : Polynomial ℝ) where
  A : Action
  eqn : ∀ t : ℝ, 0 < t → HasDerivAt A.run (P.eval t / t^(k+1)) t

namespace Primitive

variable (H : Primitive k P)

lemma tag_pos (t : ℝ) : 0 < H.A.tag t := Real.exp_pos _

lemma tag_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt H.A.tag (H.A.tag x * -(P.eval x / x^(k+1))) x :=
  (H.eqn x hx).neg.exp

lemma monotone (hp : P.eval 0 < 0) :
    ∃ r > 0, MonotoneOn H.A.tag (Ioo 0 r) := by
  have ha : AnalyticAt ℝ (fun t => P.eval t) 0 := analyticAt_id.aeval_polynomial P
  have he : ∀ᶠ t in right, P.eval t < 0 :=
    (ha.continuousAt.eventually_lt continuousAt_const hp).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr,hp⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp he
  refine ⟨r,hr,StrictMonoOn.monotoneOn (strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun _ ht => (H.tag_deriv ht.1).continuousAt.continuousWithinAt) ?_)⟩
  intro t ht
  have ht := interior_subset ht
  rw [(H.tag_deriv ht.1).deriv]
  exact mul_pos (H.tag_pos t) (neg_pos.mpr (div_neg_of_neg_of_pos (hp ht) (pow_pos ht.1 _)))

end Primitive

namespace Fiber

variable (V : Fiber k P B) (H : Primitive k P)

def integral : Integral (preparedField k P B) V.r V.s := by
  let J := fun p : Point => H.A.tag p.1 • V.V p
  have hd (p : Point) (hp : p ∈ region V.r V.s) (v : Point) :
      fderiv ℝ J p v = H.A.tag p.1 • fderiv ℝ V.V p v +
        (H.A.tag p.1 * -(P.eval p.1 / p.1^(k+1)) * v.1) • V.V p := by
    have ha := (H.tag_deriv hp.1.1).comp_hasFDerivAt p (hasFDerivAt_id (𝕜 := ℝ) p).fst
    have he := (ha.smul (V.analytic p hp).differentiableAt.hasFDerivAt).fderiv
    have hi := congrArg (fun L : Point →L[ℝ] ℂ => L v) he
    change fderiv ℝ J p v = _ at hi
    simpa using hi
  refine ⟨J,?_,?_,?_,fun p hp => pow_pos hp.1.1 _⟩
  · intro p hp
    exact ((analytic_tag H.A hp.1.1).comp analyticAt_fst).smul (V.analytic p hp)
  · intro p hp
    rw [hd p hp,V.equation p hp,smul_smul,←add_smul]
    have hn := pow_ne_zero (k+1) hp.1.1.ne'
    have he : H.A.tag p.1 * P.eval p.1 +
        H.A.tag p.1 * -(P.eval p.1 / p.1^(k+1)) * (preparedField k P B p).1 = 0 := by
      unfold preparedField
      dsimp only
      field_simp
      ring
    rw [he,zero_smul]
  · intro p hp
    rw [hd p hp]
    simpa using mul_pos (H.tag_pos p.1) (V.increasing p hp)

lemma J_eq (p : Point) : (V.integral H).J p = (H.A.tag p.1 : ℂ) * V.V p := rfl

lemma I_eq (p : Point) : (V.integral H).I p = H.A.tag p.1 * (V.V p).re := by
  simp [Integral.I,V.J_eq]

lemma estimate {p : Point} (hp : p ∈ region V.r V.s) :
    |(V.V p).re - p.2| < V.s / 8 := by
  simpa using (Complex.abs_re_le_norm (V.V p - (p.2 : ℂ))).trans_lt (V.near p hp)

lemma tends : Tendsto (V.integral H).I (𝓝[region V.r V.s] 0) (𝓝 0) := by
  have ht : Tendsto (Prod.fst : Point → ℝ) (𝓝[region V.r V.s] 0) right :=
    tendsto_nhdsWithin_iff.mpr ⟨fst_zero.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono (fun _ hp => hp.1.1)⟩
  have hh : Tendsto (fun p : Point => H.A.tag p.1 * (2*V.s)) (𝓝[region V.r V.s] 0) (𝓝 0) := by
    simpa using (H.A.tag_tends.comp ht).mul_const (2*V.s)
  apply squeeze_zero_norm' _ hh
  filter_upwards [eventually_mem_nhdsWithin] with p hp
  rw [V.I_eq,Real.norm_eq_abs,abs_mul,abs_of_pos (H.tag_pos _)]
  have hi := abs_lt.mp (V.estimate hp)
  apply mul_le_mul_of_nonneg_left _ (H.tag_pos _).le
  rw [abs_le]
  constructor <;> linarith [hp.2.1,hp.2.2,V.sp]

lemma tends_source {c : ℝ} (hc : c ∈ Ioo 0 V.s) :
    Tendsto (fun t => (V.integral H).J (t,c)) right (𝓝 0) := by
  simpa only [V.J_eq,Complex.ofReal_zero,zero_mul,comp_apply] using
    (Complex.continuous_ofReal.continuousAt.tendsto.comp H.A.tag_tends).mul (V.limit c hc)

end Fiber
end Dulac.SaddleNode
