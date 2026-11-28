/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.LinesAux.Velocity.Geometry

/-! # Shape and Busemann errors along a line of nonzero velocity -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartC.Calibration

theorem tendsto_error_div {e : ℤ × ℤ → ℝ}
    (he : Tendsto (fun z => |e z| / ‖toPlane z‖) cofinite (𝓝 0))
    {X : ℕ → ℤ × ℤ} (hX : Function.Injective X) {V : Plane}
    (hV : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (X n)) atTop (𝓝 V)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * e (X n)) atTop (𝓝 0) := by
  have hesc : Tendsto X atTop cofinite := Nat.cofinite_eq_atTop ▸ hX.tendsto_cofinite
  have hlim := (he.comp hesc).mul hV.norm
  simp only [zero_mul] at hlim
  apply tendsto_zero_iff_norm_tendsto_zero.2
  refine hlim.congr' ?_
  filter_upwards [(Shape.tendsto_norm_toPlane_cofinite.comp hesc).eventually
    (eventually_gt_atTop 0)] with n hn
  dsimp only [Function.comp_apply] at hn ⊢
  have hi : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg n)
  simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hi]
  field_simp [ne_of_gt hn]

theorem tendsto_defect_div {ω : Config} {μ : PlaneNorm} {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    {r : Plane →L[ℝ] ℝ}
    (hshape : Tendsto (fun z => |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| /
      ‖toPlane z‖) cofinite (𝓝 0))
    (hlin : Tendsto (fun z => |B 0 z - r (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0))
    {X : ℕ → ℤ × ℤ} (hX : Function.Injective X) {V : Plane}
    (hV : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • toPlane (X n)) atTop (𝓝 V))
    (hmatch : μ.1 V = r V) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ((passageTime ω 0 (X n) : ℝ) - B 0 (X n)))
      atTop (𝓝 0) := by
  have hT := tendsto_error_div hshape hX hV
  have hB := tendsto_error_div hlin hX hV
  have hμ := ((Convex.continuous_seminorm μ.1).tendsto V).comp hV
  have hr := r.continuous.tendsto V |>.comp hV
  have h := (hT.add (hμ.sub hr)).sub hB
  rw [hmatch, sub_self, add_zero, sub_zero] at h
  refine h.congr fun n => ?_
  dsimp only [Function.comp_apply]
  have hi : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg n)
  simp only [map_smul_eq_mul, map_smul, smul_eq_mul,
    Real.norm_eq_abs, abs_of_nonneg hi]
  ring

end AhlbergHoffman.A2.PartC.Calibration
