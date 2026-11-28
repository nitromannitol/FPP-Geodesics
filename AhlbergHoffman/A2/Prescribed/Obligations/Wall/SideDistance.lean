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
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.SideDistanceAux

/-!
# Intrinsic side distances are attained, symmetric and satisfy the triangle inequality
Part II, Section 3.1 (intrinsic side distance D: attainment from ordinary properness; the triangle inequality is used throughout Part II, Sections 3.1 and 3.2).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Intrinsic side distances are attained, symmetric and satisfy the triangle inequality** (Part II, Section 3.1). On a metric configuration, for any set `S` of sites: if some walk inside `S` joins `a` to
`b`, there is a walk inside `S` whose cost is the intrinsic distance `D(a, b) = sideDist ω S a b`; and `D` is symmetric
and satisfies the triangle inequality (in `[0, ∞]`). -/
theorem sideDist_attained_triangle (ω : Config) (hω : IsMetricConfig ω) (S : Set (ℤ × ℤ)) :
    (∀ a b : ℤ × ℤ, (∃ p : grid.Walk a b, ∀ v ∈ p.support, v ∈ S) →
      ∃ p : grid.Walk a b, (∀ v ∈ p.support, v ∈ S) ∧
        ((walkCost ω p : NNReal) : ENNReal) = sideDist ω S a b) ∧
    (∀ a b c : ℤ × ℤ, sideDist ω S a c ≤ sideDist ω S a b + sideDist ω S b c) ∧
    (∀ a b : ℤ × ℤ, sideDist ω S a b = sideDist ω S b a) := by
  exact ⟨fun _ _ h => sideDist_exists_minimizer hω h, sideDist_triangle hω S, sideDist_symm ω S⟩

end AhlbergHoffman.A2.Prescribed
