/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Strip
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Prescribed.Core.Staircase
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.Infra.Planar.Line
public import AhlbergHoffman.Infra.Planar.Lattice
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.StaircaseLine
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.RadialSeparationFrameAuxMain

/-!
# The two forward staircases separate the rear from the front, normalized frame
Part II, Section 3.2 (the minimizer from p to z hits one of the two forward staircases from c: the separation argument).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **The two forward staircases separate the rear from the front, normalized frame** (Part II, Section 3.2). Let `w₁, w₂` be period words whose displacements `q₁, q₂` both point to the right (`q_j.1 > 0`)
and are not parallel, and `u` a unit vector strictly between them (`u = s q₁ + t q₂`, `s, t > 0`). Then there are `ε > 0` and
`R₀` such that, for every site `c` and every walk `Γ` from `p` to `z` with `|z - c| ≥ R₀`, the direction of `z - c` within `ε` of
`u`, `|p - c| ≥ R₀` and the direction of `p - c` within `ε` of `-u`, the walk `Γ` visits one of the two forward staircases
`ℓ_j([0, ∞))`, `ℓ_j = staircaseLine c w_j`. -/
theorem exists_mem_support_staircases_of_opposite_frame (w₁ w₂ : List (ℤ × ℤ)) (hw₁ : IsPeriodWord w₁)
    (hw₂ : IsPeriodWord w₂) (h₁ : 0 < w₁.sum.1) (h₂ : 0 < w₂.sum.1)
    (hdet : w₁.sum.1 * w₂.sum.2 - w₁.sum.2 * w₂.sum.1 ≠ 0) (u : Plane) (_hu : ‖u‖ = 1)
    (hbr : ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ u = s • toPlane w₁.sum + t • toPlane w₂.sum) :
    ∃ ε R₀ : ℝ, 0 < ε ∧ ∀ (c p z : ℤ × ℤ) (Γ : grid.Walk p z), R₀ ≤ ‖toPlane (z - c)‖ →
      ‖unitDir (z - c) - u‖ < ε → R₀ ≤ ‖toPlane (p - c)‖ → ‖unitDir (p - c) + u‖ < ε →
        ∃ v ∈ Γ.support, v ∈ staircaseLine c w₁ '' Set.Ici 0 ∨ v ∈ staircaseLine c w₂ '' Set.Ici 0 := by
  exact radialFrame_main w₁ w₂ hw₁ hw₂ h₁ h₂ hdet u hbr

end AhlbergHoffman.A2.Prescribed
