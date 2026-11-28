/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.Infra.Planar.Line
public import AhlbergHoffman.Infra.Planar.LineWinding
public import AhlbergHoffman.Infra.Planar.TreeOrder
public import AhlbergHoffman.Infra.Planar.Cocycle
public import AhlbergHoffman.Infra.RayGlue
public import AhlbergHoffman.A2.Faces.Obligations.Order.FaceRaysAux

/-!
# Disjoint rays from corners of a face are in the order of the corners
Part II, Section 5.1 (eq:face-index, order at the centre: three disjoint arcs from the centre of a face have the order of their tails).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Disjoint rays from corners of a face are in the order of the corners** (Part II, Section 5.1, `eq:face-index`, order at the centre). On a metric configuration, let three geodesic rays
have pairwise disjoint ranges and start at three of the four corners of a unit face, in the counterclockwise order
of the face. Then their ends are in counterclockwise order. -/
theorem endsCCW_of_disjoint_rays_at_face (ω : Config) (hω : IsMetricConfig ω) (z : ℤ × ℤ)
    (g₁ g₂ g₃ : ℕ → ℤ × ℤ) (h₁ : g₁ ∈ rays ω (g₁ 0)) (h₂ : g₂ ∈ rays ω (g₂ 0))
    (h₃ : g₃ ∈ rays ω (g₃ 0)) (hcorners : [g₁ 0, g₂ 0, g₃ 0].Sublist (unitFace z))
    (h₁₂ : Disjoint (range g₁) (range g₂)) (h₂₃ : Disjoint (range g₂) (range g₃))
    (h₁₃ : Disjoint (range g₁) (range g₃)) :
    EndsCCW g₁ g₂ g₃ := by
  exact endsCCW_of_disjoint_planar_rays_at_face z (Glue.isRay_planar hω.1 h₁.2)
    (Glue.isRay_planar hω.1 h₂.2) (Glue.isRay_planar hω.1 h₃.2) hcorners h₁₂ h₂₃ h₁₃

end AhlbergHoffman.A2.Faces
