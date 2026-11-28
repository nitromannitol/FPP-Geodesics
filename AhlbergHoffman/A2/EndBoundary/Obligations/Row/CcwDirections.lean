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
public import AhlbergHoffman.A2.Statements.OtherEdges
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.CcwDirectionsAux
public import AhlbergHoffman.Infra.RayGlue

/-!
# Ends with distinct asymptotic directions are ordered like their directions
Part IV, Section 6 ("for a given sign the two ends of that pair lie in the signed angular cell ... disjoint blocks of one cyclic list"; same device as eq:class-variation, Part II, Section 5.2): rays with distinct asymptotic directions are ordered as their directions.
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.EndBoundary

/-- **Ends with distinct asymptotic directions are ordered like their directions** (Part IV, Section 6). On a metric configuration, let `g₁, g₂, g₃` be rays with single accumulation directions
`u₁, u₂, u₃` which are in strict counterclockwise cyclic order. Then the ends of `g₁, g₂, g₃` are in counterclockwise
cyclic order. -/
theorem endsCCW_of_dir_argCCW (ω : Config) (hω : IsMetricConfig ω) (g₁ g₂ g₃ : ℕ → ℤ × ℤ)
    (h₁ : g₁ ∈ rays ω (g₁ 0)) (h₂ : g₂ ∈ rays ω (g₂ 0)) (h₃ : g₃ ∈ rays ω (g₃ 0))
    (u₁ u₂ u₃ : Plane) (hd₁ : dir g₁ = {u₁}) (hd₂ : dir g₂ = {u₂}) (hd₃ : dir g₃ = {u₃})
    (hccw : ArgCCW ⟨u₁ 0, u₁ 1⟩ ⟨u₂ 0, u₂ 1⟩ ⟨u₃ 0, u₃ 1⟩) :
    EndsCCW g₁ g₂ g₃ := by
  exact ccwDirections_endsCCW (Glue.isRay_planar hω.1 h₁.2) (Glue.isRay_planar hω.1 h₂.2)
    (Glue.isRay_planar hω.1 h₃.2) hd₁ hd₂ hd₃ hccw

end AhlbergHoffman.A2.EndBoundary
