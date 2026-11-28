/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Obligations.AllRays.LinearExtreme
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.BusemannLinearUnique

/-!
# Helpers for the slope set equality `slopeSet P = E_*`

* `slopeSetEq_mem_extremeSlopes`: the slope of a canonical family is extreme (the inclusion `⊆`);
* `slopeSetEq_tangent_direction`: a tangent form is the unique supporting form at a boundary point
  `p`, and `‖p‖⁻¹ • p` is then a smooth direction with `(μ u)⁻¹ • u = p`.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- The slope of a canonical family is an extreme point of the dual ball: the ray `G ω 0` is
Busemann-linear to its slope `r` and, by all-ray linearity, to some extreme slope `ρ`; the two
asymptotes coincide. -/
theorem slopeSetEq_mem_extremeSlopes (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) {r : Plane →L[ℝ] ℝ}
    (hr : r ∈ slopeSet P) : r ∈ extremeSlopes μ := by
  obtain ⟨G, hG⟩ := hr
  obtain ⟨ω, hray, hlin, hall⟩ := (hG.1.2.1.and (hG.2.and
    (ae_rays_busemannLinear_extreme P hP μ hμ))).exists
  obtain ⟨ρ, hρ, hBρ, -⟩ := hall 0 (G ω 0) (hray 0)
  rw [busemannLinearTo_unique ω (G ω 0) r ρ hlin hBρ]
  exact hρ

/-- A tangent form `r` is the unique supporting form at a boundary point `p`; then
`u = ‖p‖⁻¹ • p` is a smooth direction with `(μ u)⁻¹ • u = p` and `supportSet μ p = {r}`. -/
theorem slopeSetEq_tangent_direction (μ : PlaneNorm) {r : Plane →L[ℝ] ℝ} (hT : IsTangent μ r) :
    ∃ u : Plane, IsSmoothDirection μ u ∧ supportSet μ ((μ.1 u)⁻¹ • u) = {r} := by
  obtain ⟨p, hp1, hrp, hrB, huniq⟩ := hT
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp1
  have hn : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp0
  have hμu : μ.1 (‖p‖⁻¹ • p) = ‖p‖⁻¹ := by
    rw [map_smul_eq_mul, hp1, mul_one, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg p))]
  have hpu : (μ.1 (‖p‖⁻¹ • p))⁻¹ • (‖p‖⁻¹ • p) = p := by
    rw [hμu, inv_inv, smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hsupp : supportSet μ p = {r} := by
    ext σ
    constructor
    · rintro ⟨⟨p', -, -, hσB⟩, hσp⟩
      exact huniq σ ⟨hσp, hσB⟩
    · intro h
      rw [mem_singleton_iff] at h
      subst h
      exact ⟨⟨p, hp1, hrp, hrB⟩, hrp⟩
  refine ⟨‖p‖⁻¹ • p, ⟨?_, ?_⟩, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  · rw [hpu]
    exact ⟨hp1, r, hsupp⟩
  · rw [hpu]
    exact hsupp

end AhlbergHoffman.A2.Prescribed
