module

public import Dulac.Surface.Tilt

@[expose] public section

/-! # Exceptional charts and the image of the physical region -/

namespace Dulac.Surface.Tilt

open Filter Set Function Resolution
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {D : Set E} {p : E} {B : Patch D p} {G : Frame B} {S : Energy E}
  {v : E} {a : ℝ} (H : Tilt G S v a)

noncomputable section

omit [CompleteSpace E] in
theorem increment :
    ∀ᶠ u in 𝓝 (0 : Plane), B.lift (down a u) - p = u.1 • H.tangent u := by
  filter_upwards [(down_lim a).eventually G.dl] with u hu
  rw [hu]
  nth_rw 2 [down_tip]
  exact map_smul _ _ _

theorem plane_tangent :
    ∀ᶠ u in 𝓝 (0 : Plane), G.c (B.lift (down a u)) (H.tangent u) = tip a u := by
  filter_upwards [H.increment, (down_lim a).eventually B.cl,
    (B.lt.comp (down_lim a)).eventually G.dc] with u hi hc hd
  by_cases hn : u.1 = 0
  · have he : down a u = 0 := by rw [down_tip, hn, zero_smul]
    simp only [tangent, he, B.l0, G.inverse]
  · change B.coord (B.lift (down a u)) = _ at hd
    simp only [comp_apply] at hd
    rw [hi, map_smul, hc] at hd
    nth_rw 1 [down_tip] at hd
    exact smul_right_injective Plane hn hd.symm

theorem cl : ∀ᶠ u in 𝓝 (0 : Plane), H.coord (H.lift u) = u := by
  filter_upwards [H.plane_tangent, (down_lim a).eventually B.cl,
    H.af.continuousAt.eventually_ne H.fn] with u ht hc hf
  have he : G.dir (H.lift u) = H.factor u • tip a u := by
    unfold Frame.dir lift
    rw [map_smul, ht]
  rw [coord, he]
  simp only [lift, hc]
  simp [tip, hf, down]

theorem agrees : ∀ᶠ u in 𝓝 (0 : Plane), 0 < H.e * u.1 →
    B.lift (down a u) ≠ p ∧ H.lift u = S.up p (B.lift (down a u)) ∧
      H.factor u = u.1 / S.len (B.lift (down a u) - p) := by
  filter_upwards [H.increment, H.atangent.continuousAt.eventually_ne H.tangent_ne]
    with u hi hn hp
  have hu := right_ne_zero_of_mul hp.ne'
  have hb : B.lift (down a u) ≠ p := sub_ne_zero.mp (hi.symm ▸ smul_ne_zero hu hn)
  have hf : H.factor u = u.1 / S.len (B.lift (down a u) - p) := by
    rw [hi, S.len_scale, H.abs_eq hp, factor]
    field_simp [H.en, hu, (S.len_pos hn).ne']
    exact H.sq
  refine ⟨hb,?_,hf⟩
  simp [Energy.up, lift, Energy.unit, hf, hi, smul_smul, div_eq_mul_inv, mul_comm]

theorem physical :
    ∀ᶠ u in 𝓝 (0 : Plane), H.lift u ∈ S.lifted D p ↔
      0 < H.e * u.1 ∧ B.lift (down a u) ∈ D := by
  have hl : Tendsto H.lift (𝓝 0) (𝓝 (p,v)) := by simpa [H.l0] using H.al.continuousAt.tendsto
  filter_upwards [H.agrees, hl.eventually H.base, hl.eventually (G.plane_ray S v),
    (down_lim a).eventually B.cl] with u he hb hr hc
  constructor
  · intro hm
    have hs := subset_closure hm
    obtain ⟨x,hx,hxu⟩ := hm
    have hxe : x = B.lift (down a u) := congrArg Prod.fst hxu
    have h₁ : u.1 = S.len (x - p) * (G.dir (H.lift u)).1 := by
      have hh := congrArg Prod.fst (hr hs)
      change (B.coord (B.lift (down a u))).1 = _ at hh
      rw [hc] at hh
      simpa only [lift, down, hxe, Prod.smul_fst, smul_eq_mul] using hh
    rw [h₁, mul_left_comm]
    exact ⟨mul_pos (S.len_pos (sub_ne_zero.mpr hx.2)) (hb hs).1, hxe ▸ hx.1⟩
  · rintro ⟨hp,hd⟩
    exact ⟨_,⟨hd,(he hp).1⟩,(he hp).2.1.symm⟩

theorem interior : ∀ᶠ u in 𝓝 (0 : Plane), H.lift u ∈ S.lifted D p →
    H.lift ⁻¹' S.lifted D p ∈ 𝓝 u := by
  filter_upwards [eventually_eventually_nhds.mpr H.physical,
    (down_lim a).eventually B.interior] with u he hi hm
  obtain ⟨hs,hb⟩ := he.self_of_nhds.mp hm
  have hpos : Continuous (fun u : Plane => H.e * u.1) := continuous_const.mul continuous_fst
  filter_upwards [he, hpos.continuousAt (Ioi_mem_nhds hs),
    (down_an a u).continuousAt (hi hb)] with w hw hs' hb'
  exact hw.mpr ⟨hs',hb'⟩

/-- The exceptional power is divided out using positive ambient
length. The signed ratio in the new planar rate extends analytically. -/
def patch (k : ℕ) (r s : Poly) : Patch (S.lifted D p) (p,v) where
  coord := H.coord
  lift := H.lift
  c0 := H.c0
  l0 := H.l0
  ac := H.ac
  al := H.al
  lc := H.lc
  cl := H.cl
  interior := H.interior
  P := r
  Q := s
  rate := fun u => B.rate (down a u) * H.factor u ^ k
  ar := (B.ar.comp_of_eq (down_an _ _) (down_zero a)).mul (H.af.pow k)
  nz := by simpa using mul_ne_zero B.nz (pow_ne_zero k H.fn)

end
end Dulac.Surface.Tilt
