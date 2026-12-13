module

public import Dulac.Algebra.Domains
public import Dulac.Algebra.Uniqueness
public import Dulac.Algebra.CurveAnalytic

@[expose] public section

/-!
# Recovery on independent domains from one-variable recovery (Theorem 4.6)

An analytic representative vanishing as an orthant germ vanishes everywhere on
the common angular region. This supplies a *single* domain for all possibly
infinitely many zero coefficient germs before applying scalar slice recovery.
The scalar recovery implication is a hypothesis here.
-/

noncomputable section

open Filter Topology
open scoped NNReal

namespace Dulac.Algebra

variable {n : ℕ}

namespace Region

/-- The centred positive polyray expressed in real logarithmic coordinates. -/
def ray (A : Region n) : Set (Point n) := {x | ∀ i, (A.core i).L < x i}

theorem isOpen_ray (A : Region n) : IsOpen A.ray :=
  isOpen_iff_mem_nhds.mpr fun _ hx =>
    eventually_all.mpr fun i => (continuous_apply i).continuousAt (lt_mem_nhds (hx i))

theorem eqOn_zero_of_real_common {A : Region n} {f : CPoint n → ℂ} {z₀ : CPoint n}
    (hf : CurveAnalytic f A.common) (hz : z₀ ∈ A.common)
    (h : ∀ᶠ x : Point n in 𝓝 0, f (z₀ + ofR x) = 0) : Set.EqOn f 0 A.common := by
  refine hf.eqOn_zero A.isOpen_common A.isPathConnected_common.isConnected.isPreconnected hz
    (eventuallyEq_zero_of_real_aux ?_ h)
  filter_upwards [A.isOpen_common.mem_nhds hz] with z hZ γ t hγ he
  exact hf hγ (he ▸ hZ)

theorem eqOn_zero_of_ray {A : Region n} {f : CPoint n → ℂ}
    (hf : CurveAnalytic f A.common) (he : ∀ x ∈ A.ray, f (ofR x) = 0) :
    Set.EqOn f 0 A.common := by
  let x₀ : Point n := fun i => (A.core i).L + 1
  have hx : x₀ ∈ A.ray := fun _ => lt_add_one _
  apply eqOn_zero_of_real_common hf (A.real_mem hx)
  have ht : Tendsto (fun x => x₀ + x) (𝓝 0) (𝓝 x₀) := by
    simpa only [add_zero, id_eq] using (tendsto_id.const_add x₀ :
      Tendsto (fun x => x₀ + x) (𝓝 0) (𝓝 (x₀ + 0)))
  filter_upwards [ht.eventually (A.isOpen_ray.mem_nhds hx)] with y hy
  rw [← ofR_add]
  exact he _ hy

/-- Restriction to unrotated positive arguments at direction `d`. -/
def values (d : Point n) (f : CPoint n → ℂ) (x : Point n) : ℂ :=
  f (coords d x)

/-- A direction and a connected representative domain suffice for identity.
No estimates on the domain outside the orthant are needed. -/
theorem eqOn_zero_iff_values {A : Region n} {d : Point n} {f : CPoint n → ℂ}
    (hd : A.admissible d) (hf : CurveAnalytic f A.common) :
    Set.EqOn f 0 A.common ↔ values d f =ᶠ[orthant n] 0 := by
  constructor
  · intro h
    exact (A.eventually_common hd).mono fun _ hx => h hx
  · intro h
    obtain ⟨δ, hδ, he⟩ := eventually_orthant.mp ((A.eventually_common hd).and h)
    let x : Point n := fun _ => δ / 2
    have hx : x ∈ box n δ := fun _ => ⟨half_pos hδ, half_lt_self hδ⟩
    refine eqOn_zero_of_real_common hf (he x hx).1 ?_
    let e : Point n → Point n := fun y i => x i * Real.exp (-y i)
    have hevent : ∀ᶠ y in 𝓝 (0 : Point n), e y ∈ box n δ := by
      refine eventually_all.mpr fun i => ?_
      have hc : Continuous (fun y => e y i) := by unfold e; fun_prop
      have hm : e 0 i ∈ Set.Ioo 0 δ := by simpa [e] using hx i
      exact hc.continuousAt (isOpen_Ioo.mem_nhds hm)
    filter_upwards [hevent] with y hy
    have hc : coords d (e y) = coords d x + ofR y := by
      funext i
      apply Complex.ext
      · simp [coords, ofR, e, Real.log_mul (hx i).1.ne' (Real.exp_ne_zero _), add_comm]
      · simp [coords, ofR]
    rw [← hc]
    exact (he _ hy).2

/-- Project the last coordinate away. -/
def init (A : Region (n + 1)) : Region n where
  core := Fin.init A.core
  weights := A.weights.image Fin.init
  θ := A.θ
  angle_pos := A.angle_pos

theorem angle_init (k : Exponent (n + 1)) (d : Point (n + 1)) :
    angle k d = angle (Fin.init k) (Fin.init d) +
      (k (Fin.last n) : ℝ) * |d (Fin.last n)| := by
  simp only [angle, Fin.sum_univ_castSucc, Fin.init]

theorem admissible_init {A : Region (n + 1)} {d : Point (n + 1)} (hd : A.admissible d) :
    A.init.admissible (Fin.init d) := by
  intro l hl
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hl
  have he := hd k hk
  rw [angle_init] at he
  exact (le_add_of_nonneg_right (mul_nonneg (k _).property (abs_nonneg _))).trans_lt he

theorem ray_init {A : Region (n + 1)} {x : Point (n + 1)} (hx : x ∈ A.ray) :
    Fin.init x ∈ A.init.ray :=
  fun i => hx i.castSucc

theorem common_init {A : Region (n + 1)} {z : CPoint (n + 1)} (hz : z ∈ A.common) :
    Fin.init z ∈ A.init.common :=
  ⟨fun i => hz.1 i.castSucc, admissible_init hz.2⟩

/-- Implication from scalar recovery at *every* fixed centred real fibre.
The scalar coefficient in that fibre is the actual coefficient times a
nonzero phase, which does not affect its vanishing. -/
def SliceRecovery (A : Region (n + 1)) (f : CPoint (n + 1) → ℂ)
    (c : ℝ≥0 → CPoint n → ℂ) : Prop :=
  ∀ x ∈ A.ray, (∀ a, c a (ofR (Fin.init x)) = 0) → f (ofR x) = 0

theorem SliceRecovery.detect {A : Region (n + 1)} {f : CPoint (n + 1) → ℂ}
    {c : ℝ≥0 → CPoint n → ℂ} {d : Point (n + 1)} (hs : A.SliceRecovery f c)
    (hd : A.admissible d) (hf : CurveAnalytic f A.common)
    (hc : ∀ a, CurveAnalytic (c a) A.init.common)
    (h0 : ∀ a, values (Fin.init d) (c a) =ᶠ[orthant n] 0) :
    values d f =ᶠ[orthant (n + 1)] 0 := by
  have hz : ∀ a, Set.EqOn (c a) 0 A.init.common :=
    fun a => (eqOn_zero_iff_values (admissible_init hd) (hc a)).mpr (h0 a)
  refine (eqOn_zero_iff_values hd hf).mp <| eqOn_zero_of_ray hf fun x hx => ?_
  exact hs x hx fun a => hz a (A.init.real_mem (ray_init hx))

/-- The analytic conditions under which a last-coordinate extraction may be
used in the proof of Lemma 4.18. -/
theorem SliceRecovery.expands {A : Region (n + 1)} {f : CPoint (n + 1) → ℂ}
    {c : ℝ≥0 → CPoint n → ℂ} {d : Point (n + 1)} {F : Exponent (n + 1) → ℂ}
    (hs : A.SliceRecovery f c) (hd : A.admissible d) (hf : CurveAnalytic f A.common)
    (hc : ∀ a, CurveAnalytic (c a) A.init.common)
    (hcut : Cutoffs (values d f) (fun a => values (Fin.init d) (c a)))
    (hfaces : ∀ a, Expands (values (Fin.init d) (c a)) (fun α => F (Fin.snoc α a))) :
    Expands (values d f) F :=
  .snoc _ hcut (hs.detect hd hf hc) hfaces

end Region
end Dulac.Algebra
