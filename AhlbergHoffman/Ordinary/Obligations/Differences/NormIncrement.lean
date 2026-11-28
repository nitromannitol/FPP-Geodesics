/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
import AhlbergHoffman.Ordinary.Obligations.Differences.NormIncrementAuxGeometry

/-!
# The norm difference along a long segment

Source: Part I, Section 7 and (7.6) ("the gradient along the segment from z - b to z converges uniformly to F_u ... integration gives the first-order term").
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The norm difference along a long segment** (Part I, Section 7 and (7.6)). Let `μ` be a norm on the plane that is
differentiable away from `0`, `u` a unit vector and `ε > 0`. There are `δ > 0` and `M ≥ 2` such that for all `z, b` with
`M ‖b‖ ≤ ‖z‖` and `z / ‖z‖` within `δ` of `u` one has `|μ z - μ (z - b) - Dμ(u) b| ≤ ε ‖b‖`. -/
theorem abs_norm_sub_norm_sub_fderiv_le (μ : PlaneNorm) (hd : ∀ x : Plane, x ≠ 0 → DifferentiableAt ℝ (⇑μ.1) x)
    (u : Plane) (hu : ‖u‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ M : ℝ, 2 ≤ M ∧ ∀ z b : Plane, M * ‖b‖ ≤ ‖z‖ → ‖‖z‖⁻¹ • z - u‖ ≤ δ →
      |μ.1 z - μ.1 (z - b) - fderiv ℝ (⇑μ.1) u b| ≤ ε * ‖b‖ := by
  exact NormIncrementAux.exists_delta_M μ hd u hu hε

end AhlbergHoffman.Ordinary
