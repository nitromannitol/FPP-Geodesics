/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.MidpointAux.CornerGeometry
public import AhlbergHoffman.A2.PartC.Barrier.Support

/-! # Interior supports have singleton contact arcs -/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartC.Barrier

theorem eq_of_two_distinct_supports {μ : PlaneNorm} {p q : Plane}
    (hp : μ.1 p = 1) {a b : Plane →L[ℝ] ℝ}
    (ha : a ∈ supportSet μ p) (hb : b ∈ supportSet μ p) (hab : a ≠ b)
    (hqa : a q = 1) (hqb : b q = 1) : q = p := by
  have hp0 : p ≠ 0 := by
    intro h
    simp only [h, map_zero, zero_ne_one] at hp
  let m : ℝ := p 0 ^ 2 + p 1 ^ 2
  have hm : m ≠ 0 := by
    intro h
    have h0 : p 0 = 0 := by dsimp [m] at h; nlinarith [sq_nonneg (p 1)]
    have h1 : p 1 = 0 := by dsimp [m] at h; nlinarith [sq_nonneg (p 0)]
    apply hp0
    ext i
    fin_cases i
    · exact h0
    · exact h1
  let s : ℝ := (q 0 * p 0 + q 1 * p 1) / m
  let t : ℝ := (p 0 * q 1 - p 1 * q 0) / m
  have hq : q = s • p + t • planeRot p := by
    ext i
    fin_cases i
    · simp only [s, t, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        planeRot]
      field_simp [hm]
      dsimp [m]
      ring
    · simp only [s, t, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        planeRot]
      field_simp [hm]
      dsimp [m]
      ring
  have hne : a (planeRot p) ≠ b (planeRot p) := fun h =>
    hab (cornerSupportParam_injective hp ha hb h)
  rw [hq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ha.2, mul_one] at hqa
  rw [hq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hb.2, mul_one] at hqb
  have ht : t = 0 := by
    have he : t * (a (planeRot p) - b (planeRot p)) = 0 := by
      nlinarith only [hqa, hqb]
    exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hne)
  have hs : s = 1 := by simpa only [ht, zero_mul, add_zero] using hqa
  simpa only [hs, ht, one_smul, zero_smul, add_zero] using hq

theorem contactArc_eq_singleton_of_supportInterior_corner {μ : PlaneNorm} {p : Plane}
    (hcorner : IsCorner μ p) {r : Plane →L[ℝ] ℝ} (hr : r ∈ supportInterior μ p) :
    contactArc μ r = {‖p‖⁻¹ • p} := by
  have hp : μ.1 p = 1 := hcorner.1
  have hp0 : p ≠ 0 := by intro h; simp only [h, map_zero, zero_ne_one] at hp
  have hpn : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  have hmem : ‖p‖⁻¹ • p ∈ contactArc μ r := by
    constructor
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpn.ne']
    · rw [map_smul_eq_mul, map_smul, smul_eq_mul, hp, hr.1.2, Real.norm_eq_abs,
        abs_inv, abs_of_pos hpn]
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨hmem, ?_⟩
  intro x hx
  obtain ⟨a, b, ha, hb, hlt, -, hrepr⟩ := corner_supportSet_segment_representation hcorner
  obtain ⟨s, t, hs, ht, hst, heq⟩ := hrepr r hr.1
  have hspos : 0 < s := by
    apply lt_of_le_of_ne hs
    intro h
    have ht1 : t = 1 := by linarith only [hst, h]
    have hrb : r = b := by simpa only [← h, ht1, zero_smul, one_smul, zero_add] using heq
    exact hr.2 (hrb ▸ hb)
  have htpos : 0 < t := by
    apply lt_of_le_of_ne ht
    intro h
    have hs1 : s = 1 := by linarith only [hst, h]
    have hra : r = a := by simpa only [← h, hs1, zero_smul, one_smul, add_zero] using heq
    exact hr.2 (hra ▸ ha)
  have hμx : 0 < μ.1 x := Convex.pos_of_ne_zero μ.2 (by
    intro h
    have hn := hx.1
    rw [h, norm_zero] at hn
    exact zero_ne_one hn)
  let q : Plane := (μ.1 x)⁻¹ • x
  have hμq : μ.1 q = 1 := by
    dsimp only [q]
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμx),
      inv_mul_cancel₀ hμx.ne']
  have hrq : r q = 1 :=
    (mem_contactArc_iff_mem_supportSet hr.1.1 hx.1).mp hx |>.2
  have haq : a q ≤ 1 := ha.1.1.choose_spec.2.2 q hμq.le
  have hbq : b q ≤ 1 := hb.1.1.choose_spec.2.2 q hμq.le
  have hrq' : s * a q + t * b q = 1 := by
    rw [heq, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul] at hrq
    exact hrq
  have haq1 : a q = 1 := by nlinarith only [haq, hbq, hspos, htpos, hst, hrq']
  have hbq1 : b q = 1 := by nlinarith only [haq, hbq, hspos, htpos, hst, hrq']
  have hqp : q = p := eq_of_two_distinct_supports hp ha.1 hb.1
    (fun h => (ne_of_lt hlt) (congrArg (cornerSupportParam p) h)) haq1 hbq1
  have hqn : ‖q‖ = (μ.1 x)⁻¹ := by
    dsimp only [q]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμx), hx.1, mul_one]
  calc
    x = ‖q‖⁻¹ • q := by
      rw [hqn, inv_inv]
      dsimp only [q]
      rw [smul_smul, mul_inv_cancel₀ hμx.ne', one_smul]
    _ = ‖p‖⁻¹ • p := by rw [hqp]

end AhlbergHoffman.A2.PartC.Barrier
