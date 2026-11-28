/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.MidpointAux.Walks
public import AhlbergHoffman.A2.PartC.Barrier.Support
public import AhlbergHoffman.R418.Trap.Shift
public import Mathlib.Topology.Algebra.Order.Field

/-! # Displacement limits in the shared-face case

Scaling by the sum of the endpoint norms gives a convergent displacement.
A shared support makes its limit nonzero. Normalization then gives the
limiting direction, and the displacement norm tends to infinity.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC

theorem norm_smul_unitDir (z : ℤ × ℤ) : ‖toPlane z‖ • unitDir z = toPlane z := by
  by_cases hz : toPlane z = 0
  · simp only [unitDir, hz, smul_zero]
  · rw [unitDir, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]

theorem normalize_pos_smul {c : ℝ} (hc : 0 < c) (z : Plane) :
    ‖c • z‖⁻¹ • (c • z) = ‖z‖⁻¹ • z := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul, mul_inv_rev,
    mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

theorem tendsto_endpoint_norms (u v : ℕ → ℤ × ℤ)
    (huv : Tendsto (fun k => min (max |(u k).1| |(u k).2|)
      (max |(v k).1| |(v k).2|)) atTop atTop) :
    Tendsto (fun k => ‖toPlane (u k)‖) atTop atTop ∧
      Tendsto (fun k => ‖toPlane (v k)‖) atTop atTop := by
  have hcoord : Tendsto (fun k =>
      ((min (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|) : ℤ) : ℝ))
      atTop atTop := tendsto_intCast_atTop_atTop.comp huv
  constructor
  · apply tendsto_atTop_mono (fun k => ?_) hcoord
    have hle : ((min (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|) : ℤ) : ℝ) ≤
        (max |(u k).1| |(u k).2| : ℤ) := by
      exact_mod_cast (min_le_left (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|))
    exact hle.trans (by simpa only [Int.cast_max, Int.cast_abs] using toPlane_max_abs_le_norm (u k))
  · apply tendsto_atTop_mono (fun k => ?_) hcoord
    have hle : ((min (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|) : ℤ) : ℝ) ≤
        (max |(v k).1| |(v k).2| : ℤ) := by
      exact_mod_cast (min_le_right (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|))
    exact hle.trans (by simpa only [Int.cast_max, Int.cast_abs] using toPlane_max_abs_le_norm (v k))

theorem tendsto_scaled_displacement (u v : ℕ → ℤ × ℤ) {us vs : Plane} {lam : ℝ}
    (hu : Tendsto (fun k => unitDir (u k)) atTop (𝓝 us))
    (hv : Tendsto (fun k => unitDir (v k)) atTop (𝓝 vs))
    (hpos : ∀ᶠ k in atTop, 0 < ‖toPlane (u k)‖ + ‖toPlane (v k)‖)
    (hlim : Tendsto (fun k => ‖toPlane (u k)‖ /
      (‖toPlane (u k)‖ + ‖toPlane (v k)‖)) atTop (𝓝 lam)) :
    Tendsto (fun k => (‖toPlane (u k)‖ + ‖toPlane (v k)‖)⁻¹ • toPlane (v k - u k))
      atTop (𝓝 ((1 - lam) • vs - lam • us)) := by
  have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub hlim).smul hv).sub (hlim.smul hu)
  apply h.congr'
  filter_upwards [hpos] with k hk
  have hratio : 1 - ‖toPlane (u k)‖ / (‖toPlane (u k)‖ + ‖toPlane (v k)‖) =
      ‖toPlane (v k)‖ / (‖toPlane (u k)‖ + ‖toPlane (v k)‖) := by
    field_simp [hk.ne']
    ring
  rw [hratio, div_eq_mul_inv, div_eq_mul_inv, mul_comm ‖toPlane (v k)‖,
    mul_comm ‖toPlane (u k)‖, mul_smul, mul_smul,
    norm_smul_unitDir, norm_smul_unitDir, ← smul_sub, R418.toPlane_sub]

/-- The support shared by `us` and `-vs` is strictly positive on the limiting
scaled displacement after its sign is reversed. -/
theorem shared_face_displacement_ne_zero {μ : PlaneNorm} {us vs : Plane}
    (hus : ‖us‖ = 1) (hvs : ‖vs‖ = 1) {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (hshared : ∃ r ∈ supportSet μ ((μ.1 us)⁻¹ • us),
      -r ∈ supportSet μ ((μ.1 vs)⁻¹ • vs)) :
    (1 - lam) • vs - lam • us ≠ 0 := by
  obtain ⟨r, hr, hr'⟩ := hshared
  have hμu : 0 < μ.1 us := Convex.pos_of_ne_zero μ.2 (by
    intro he
    simp only [he, norm_zero, zero_ne_one] at hus)
  have hμv : 0 < μ.1 vs := Convex.pos_of_ne_zero μ.2 (by
    intro he
    simp only [he, norm_zero, zero_ne_one] at hvs)
  have hru : r us = μ.1 us :=
    ((Barrier.mem_contactArc_iff_mem_supportSet hr.1 hus).mpr hr).2.symm
  have hrv : r vs = -μ.1 vs := by
    have hh := ((Barrier.mem_contactArc_iff_mem_supportSet hr'.1 hvs).mpr hr').2
    change μ.1 vs = -(r vs) at hh
    linarith only [hh]
  intro heq
  have hval := congrArg r heq
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hru, hrv, map_zero] at hval
  have h1 : 0 < (1 - lam) * μ.1 vs := mul_pos (sub_pos.mpr hlam.2) hμv
  have h2 : 0 < lam * μ.1 us := mul_pos hlam.1 hμu
  linarith only [hval, h1, h2]

theorem tendsto_displacement_direction_and_norm (u v : ℕ → ℤ × ℤ)
    (huv : Tendsto (fun k => min (max |(u k).1| |(u k).2|)
      (max |(v k).1| |(v k).2|)) atTop atTop)
    {us vs : Plane} {lam : ℝ}
    (hu : Tendsto (fun k => unitDir (u k)) atTop (𝓝 us))
    (hv : Tendsto (fun k => unitDir (v k)) atTop (𝓝 vs))
    (hlim : Tendsto (fun k => ‖toPlane (u k)‖ /
      (‖toPlane (u k)‖ + ‖toPlane (v k)‖)) atTop (𝓝 lam))
    (hd : (1 - lam) • vs - lam • us ≠ 0) :
    Tendsto (fun k => unitDir (v k - u k)) atTop
        (𝓝 (‖(1 - lam) • vs - lam • us‖⁻¹ • ((1 - lam) • vs - lam • us))) ∧
      Tendsto (fun k => ‖toPlane (v k - u k)‖) atTop atTop := by
  let s : ℕ → ℝ := fun k => ‖toPlane (u k)‖ + ‖toPlane (v k)‖
  let f : ℕ → Plane := fun k => (s k)⁻¹ • toPlane (v k - u k)
  have hnorm := tendsto_endpoint_norms u v huv
  have hs : Tendsto s atTop atTop := hnorm.1.atTop_add_atTop hnorm.2
  have hpos : ∀ᶠ k in atTop, 0 < s k := hs.eventually (eventually_gt_atTop 0)
  have hf : Tendsto f atTop (𝓝 ((1 - lam) • vs - lam • us)) :=
    tendsto_scaled_displacement u v hu hv hpos hlim
  constructor
  · have hn := (hf.norm.inv₀ (norm_ne_zero_iff.mpr hd)).smul hf
    apply hn.congr'
    filter_upwards [hpos] with k hk
    exact normalize_pos_smul (inv_pos.mpr hk) (toPlane (v k - u k))
  · have hn := hs.atTop_mul_pos (norm_pos_iff.mpr hd) hf.norm
    apply hn.congr'
    filter_upwards [hpos] with k hk
    change s k * ‖(s k)⁻¹ • toPlane (v k - u k)‖ = ‖toPlane (v k - u k)‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk),
      ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul]

end AhlbergHoffman.A2.PartC
