module

public import Dulac.Recovery.Expansion
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section

/-!
# Uniform approximation and holomorphy

The closed-submodule definition of `Ser₀` agrees with approximation by a
single sequence of pure-power polynomials on the whole logarithmic core.
-/

noncomputable section

open Filter Topology

namespace Dulac.Recovery.Ser

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {G : Grid} {d : Core}

/-- Extend by zero to a total function, for use with `DifferentiableOn`. -/
def value (f : Ser G d E) (T : ℂ) : E := by
  classical
  exact if h : T ∈ d.domain then point G d E ⟨T,h⟩ f else 0

@[simp] theorem value_eq {T : ℂ} (hT : T ∈ d.domain) (f : Ser G d E) :
    value f T = point G d E ⟨T,hT⟩ f := by simp [value,hT]

lemma exists_approximants (f : Ser G d E) :
    ∃ p : ℕ → Poly G E, Tendsto (fun n ↦ fromPoly G d E (p n)) atTop (𝓝 f) := by
  obtain ⟨g,hg,hl⟩ := mem_closure_iff_seq_limit.mp (dense G d E f)
  choose p hp using hg
  exact ⟨p,by simpa only [hp] using hl⟩

theorem uniformly_approximable (f : Ser G d E) :
    ∃ p : ℕ → Poly G E, TendstoUniformlyOn (fun n T ↦ eval T (p n).val)
      (value f) atTop d.domain := by
  obtain ⟨p,hp⟩ := exists_approximants f
  refine ⟨p,Metric.tendstoUniformlyOn_iff.mpr fun ε he ↦ ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hp ε he] with n hn T hT
  rw [value_eq hT, dist_comm,dist_eq_norm]
  change ‖point G d E ⟨T,hT⟩ (fromPoly G d E (p n)) - _‖ < ε
  rw [← map_sub]
  exact (norm_point_le _ _).trans_lt (by rwa [dist_eq_norm] at hn)

variable [CompleteSpace E]

theorem holomorphic (f : Ser G d E) : DifferentiableOn ℂ (value f) d.domain := by
  obtain ⟨p,hp⟩ := uniformly_approximable f
  exact hp.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n ↦ (differentiable_eval (p n).val).differentiableOn)
    d.isOpen_domain

theorem of_uniform_limit {p : ℕ → Poly G E} {f : ℂ → E}
    (hf : TendstoUniformlyOn (fun n T ↦ eval T (p n).val) f atTop d.domain) :
    ∃ g : Ser G d E, Set.EqOn (value g) f d.domain := by
  let q := fun n ↦ fromPoly G d E (p n)
  have hq : CauchySeq q := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hf (ε/3) (by positivity))
    refine ⟨N,fun m hm n hn ↦ lt_of_le_of_lt (b := 2*ε/3) ?_ (by linarith)⟩
    rw [dist_eq_norm]
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro T
    change ‖eval T.val (p m).val - eval T.val (p n).val‖ ≤ _
    rw [← dist_eq_norm]
    have h₁ := hN m hm _ T.property
    have h₂ := hN n hn _ T.property
    rw [dist_comm] at h₁
    linarith [dist_triangle (eval T.val (p m).val) (f T.val) (eval T.val (p n).val)]
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete hq
  refine ⟨g,fun T hT ↦ ?_⟩
  rw [value_eq hT]
  exact tendsto_nhds_unique (((point G d E ⟨T,hT⟩).continuous.tendsto g).comp hg)
    (hf.tendsto_at hT)

end Dulac.Recovery.Ser
