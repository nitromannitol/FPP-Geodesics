/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Faces.Obligations.Cone.BusemannPositiveAux

/-!
# Equation `eq:cone-positive`
Part IV, (3.1) (eq:cone-positive).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Equation `eq:cone-positive`** (Part IV, (3.1)). Let the Busemann function `B` of
a path be asymptotically linear to a form `ρ` that is positive on a closed cone `C` away from `0`. Then for every site
`w` and every translate `p + C` of the cone, `B(w, z) > 0` for all sufficiently remote sites `z` with `z ∈ p + C`. -/
theorem busemann_pos_of_mem_translatedCone (ω : Config) (g : ℕ → ℤ × ℤ) (B : ℤ × ℤ → ℤ × ℤ → ℝ)
    (hB : IsBusemann ω g B) (ρ : Plane →L[ℝ] ℝ)
    (hlin : Tendsto (fun y : ℤ × ℤ => |B 0 y - ρ (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0))
    (C : Set Plane) (hCc : IsClosed C) (hCk : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C)
    (hρ : ∀ x ∈ C, x ≠ 0 → 0 < ρ x) (w : ℤ × ℤ) (p : Plane) :
    ∃ R : ℝ, ∀ z : ℤ × ℤ, R ≤ ‖toPlane z‖ → toPlane z - p ∈ C → 0 < B w z := by
  obtain ⟨m, hm, hmC⟩ := busemannPos_exists_mul_le C hCc hCk ρ hρ
  obtain ⟨R1, -, hR1B⟩ := busemannPos_exists_norm_bound hlin (half_pos hm)
  refine ⟨max R1 ((2 / m) * (B 0 w - ρ p + m * ‖p‖)), fun z hzR hzC => ?_⟩
  have hz1 : R1 ≤ ‖toPlane z‖ := (le_max_left _ _).trans hzR
  have hz2 : (2 / m) * (B 0 w - ρ p + m * ‖p‖) ≤ ‖toPlane z‖ := (le_max_right _ _).trans hzR
  rw [busemannPos_eq_sub hB w z]
  have h1 := hR1B z hz1
  have h2 := hmC _ hzC
  have h3 : ρ (toPlane z) = ρ p + ρ (toPlane z - p) := by rw [map_sub]; ring
  have h4 : ‖toPlane z‖ - ‖p‖ ≤ ‖toPlane z - p‖ := norm_sub_norm_le _ _
  have h5 : B 0 w - ρ p + m * ‖p‖ ≤ (m / 2) * ‖toPlane z‖ := by
    have h6 := mul_le_mul_of_nonneg_left hz2 (by positivity : 0 ≤ m / 2)
    have e : (m / 2) * ((2 / m) * (B 0 w - ρ p + m * ‖p‖)) = B 0 w - ρ p + m * ‖p‖ := by
      field_simp
    linarith
  have h7 := mul_le_mul_of_nonneg_left h4 hm.le
  nlinarith

end AhlbergHoffman.A2.Faces
