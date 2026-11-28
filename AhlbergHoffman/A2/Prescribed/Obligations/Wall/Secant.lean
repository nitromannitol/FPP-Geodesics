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
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.SecantAux

/-!
# The secant step of the cofinal bounds
Part II, Section 3.2 (secant sandwich: every form of I bounds the secant below, a supporting form at u + v/A bounds it above, compactness puts its limits in I).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **The secant step of the cofinal bounds** (Part II, Section 3.2 and (3.4)). For a norm `μ`, a unit vector `u` and
a vector `v`, with `I = I_{u/μ(u)}` the set of supporting forms at `u / μ(u)`: for every `A > 0` and `r ∈ I`,
`r(v) ≤ μ(A u + v) - A μ(u)`; and for every `ε > 0` and all large `A` some `r ∈ I` has
`μ(A u + v) - A μ(u) ≤ r(v) + ε`. -/
theorem secant_bounds (μ : PlaneNorm) (u v : Plane) (hu : ‖u‖ = 1) :
    (∀ A : ℝ, 0 < A → ∀ r ∈ supportSet μ ((μ.1 u)⁻¹ • u), r v ≤ μ.1 (A • u + v) - A * μ.1 u) ∧
      ∀ ε : ℝ, 0 < ε → ∃ A₀ : ℝ, ∀ A : ℝ, 0 < A → A₀ ≤ A →
        ∃ r ∈ supportSet μ ((μ.1 u)⁻¹ • u), μ.1 (A • u + v) - A * μ.1 u ≤ r v + ε := by
  exact ⟨secantAux_lower μ u v hu, secantAux_upper μ u v hu⟩

end AhlbergHoffman.A2.Prescribed
