module

public import Dulac.Surface.Exceptional
public import Dulac.ReturnMap.Endpoint

@[expose] public section

/-! # One-sided sections at the physical boundary -/

namespace Dulac.Surface

open Filter Set Function ReturnMap
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Set E} {p : E}

def Decided (f : ℝ → Prop) : Prop := (∀ᶠ t in right, f t) ∨ (∀ᶠ t in right, ¬ f t)

theorem Decided.congr {f g : ℝ → Prop} (h : Decided f) (he : ∀ᶠ t in 𝓝 0, g t ↔ f t) :
    Decided g := by
  have hh : ∀ᶠ t in right, g t ↔ f t := he.filter_mono nhdsWithin_le_nhds
  rcases h with h | h
  · exact .inl ((hh.and h).mono fun _ h => h.1.mpr h.2)
  · exact .inr ((hh.and h).mono fun _ h => mt h.1.mp h.2)

theorem Decided.and {f g : ℝ → Prop} (h : Decided f) (k : Decided g) :
    Decided (fun t => f t ∧ g t) := by
  rcases h with h | h
  · rcases k with k | k
    · exact .inl (h.and k)
    · exact .inr (k.mono fun _ h he => h he.2)
  · exact .inr (h.mono fun _ h he => h he.1)

theorem positive_decided {f : ℝ → ℝ} (h : AnalyticAt ℝ f 0) : Decided (fun t => 0 < f t) := by
  rcases analytic_trichotomy (analyticAt_id.add h) with h | h | h
  · exact .inr (h.mono fun t ht => by change t + f t = t at ht; linarith)
  · exact .inl (h.mono fun t ht => by change t < t + f t at ht; linarith)
  · exact .inr (h.mono fun t ht => by change t + f t < t at ht; linarith)

structure Patch.Boundary (B : Patch D p) : Prop where
  arc : ∀ f : ℝ → Plane, AnalyticAt ℝ f 0 → f 0 = 0 → Decided (fun t => B.lift (f t) ∈ D)
  side : p ∉ D → ∀ v : Plane, ∃ c : ℝ, ∀ᶠ t in 𝓝 0, B.lift (t • v) ∈ D → 0 < c * t

theorem line_an (v : E) (t : ℝ) : AnalyticAt ℝ (fun s : ℝ => s • v) t :=
  analyticAt_id.smul analyticAt_const

theorem line_lim (v : E) : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
  simpa using (line_an v 0).continuousAt.tendsto

theorem Tilt.boundary [CompleteSpace E] {B : Patch D p} {G : Frame B} {S : Energy E}
    {v : E} {a : ℝ} (H : Tilt G S v a) (k : ℕ) (r s : Poly) (hb : B.Boundary) :
    (H.patch k r s).Boundary := by
  constructor
  · intro f hf h0
    have h₁ : Decided (fun t => 0 < H.e * (f t).1) :=
      positive_decided (analyticAt_const.mul (analyticAt_fst.comp hf))
    have h₂ := hb.arc (Resolution.down a ∘ f) ((down_an _ _).comp hf) (by simp [h0])
    exact (h₁.and h₂).congr ((show Tendsto f (𝓝 0) (𝓝 0) from h0 ▸ hf.continuousAt.tendsto).eventually
      H.physical)
  · intro _ w
    refine ⟨H.e * w.1, ?_⟩
    filter_upwards [(line_lim w).eventually H.physical] with t ht hm
    simpa [mul_assoc, mul_comm, mul_left_comm] using (ht.mp hm).1

theorem small_interval {f : ℝ → Prop} (h : ∀ᶠ t in 𝓝 0, f t) :
    ∃ δ > 0, ∀ t ∈ Ioo (-δ) δ, f t := by
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff.mp h
  exact ⟨δ,hδ,fun _ ht => he (by simpa [Real.dist_eq, abs_lt] using ht)⟩

theorem Decided.uniform {f : ℝ → Prop} (h : Decided f) :
    ∃ δ > 0, ∀ t ∈ Ioo 0 δ, ∀ s ∈ Ioo 0 δ, f t → f s := by
  rcases h with h | h
  · obtain ⟨δ,hδ,he⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp h
    exact ⟨δ,hδ,fun _ _ _ hs _ => he hs⟩
  · obtain ⟨δ,hδ,he⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp h
    exact ⟨δ,hδ,fun _ ht _ _ hm => (he ht hm).elim⟩

theorem Patch.Boundary.segment {B : Patch D p} (h : B.Boundary) (v : Plane) :
    ∃ δ > (0 : ℝ), {t ∈ Ioo (-δ) δ | B.lift (t • v) ∈ D}.OrdConnected := by
  by_cases hp : p ∈ D
  · have he := B.interior.self_of_nhds (by rwa [B.l0])
    obtain ⟨δ,hδ,hf⟩ := small_interval ((line_lim v).eventually he)
    exact ⟨δ,hδ,⟨fun _ ha _ hb t ht => by
      have hu := ordConnected_Ioo.out ha.1 hb.1 ht
      exact ⟨hu,hf t hu⟩⟩⟩
  obtain ⟨c,hc⟩ := h.side hp v
  obtain ⟨δ,hδ,hc⟩ := small_interval hc
  obtain ⟨α,hα,ha⟩ := (h.arc _ (line_an v 0) (by simp)).uniform
  obtain ⟨β,hβ,hb⟩ := (h.arc _ (line_an (-v) 0) (by simp)).uniform
  let d := min δ (min α β)
  have h₁ : d ≤ δ := min_le_left _ _
  have h₂ : d ≤ α := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : d ≤ β := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨d,lt_min hδ (lt_min hα hβ),⟨?_⟩⟩
  rintro x ⟨hx, hxm⟩ y ⟨hy,hym⟩ t ht
  have htm := ordConnected_Ioo.out hx hy ht
  refine ⟨htm,?_⟩
  have hcx := hc x ⟨lt_of_le_of_lt (neg_le_neg h₁) hx.1,hx.2.trans_le h₁⟩ hxm
  have hcy := hc y ⟨lt_of_le_of_lt (neg_le_neg h₁) hy.1,hy.2.trans_le h₁⟩ hym
  rcases mul_pos_iff.mp hcx with hpos | hneg
  · exact ha _ ⟨hpos.2,hx.2.trans_le h₂⟩ _ ⟨hpos.2.trans_le ht.1,htm.2.trans_le h₂⟩ hxm
  · have hny : y < 0 := ((mul_pos_iff.mp hcy).resolve_left (fun hh => hneg.1.not_gt hh.1)).2
    have hh := hb (-y) ⟨neg_pos.mpr hny,by linarith [hy.1]⟩ (-t)
      ⟨neg_pos.mpr (ht.2.trans_lt hny),by linarith [htm.1]⟩ (by simpa using hym)
    simpa using hh

end Dulac.Surface
