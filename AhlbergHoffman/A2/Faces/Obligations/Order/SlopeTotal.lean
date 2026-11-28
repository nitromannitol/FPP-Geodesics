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
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.PartA.CyclicOrderAux
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.ExtremeSupporting

/-!
# Three distinct extreme slopes have a counterclockwise order
Part III, Lemma 3.1 and Section 3 (lem:quad#distinct-ends: distinct extreme points of the dual ball, ordered counterclockwise on the dual boundary).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Three distinct extreme slopes have a counterclockwise order** (Part III, Lemma 3.1 and Section 3). For
pairwise distinct extreme points `r₁, r₂, r₃` of the dual ball, either `(r₁, r₂, r₃)` or `(r₁, r₃, r₂)` is in
strict counterclockwise order on the dual circle. -/
theorem slopeCCW_or_slopeCCW_of_extreme (μ : PlaneNorm) (r₁ r₂ r₃ : Plane →L[ℝ] ℝ)
    (h₁ : r₁ ∈ extremeSlopes μ) (h₂ : r₂ ∈ extremeSlopes μ) (h₃ : r₃ ∈ extremeSlopes μ)
    (h₁₂ : r₁ ≠ r₂) (h₂₃ : r₂ ≠ r₃) (h₁₃ : r₁ ≠ r₃) :
    SlopeCCW r₁ r₂ r₃ ∨ SlopeCCW r₁ r₃ r₂ :=
  A2.PartA.slopeCCW_or_slopeCCW_of_supporting
    (A2.Prescribed.isSupporting_of_mem_extremeSlopes μ r₁ h₁)
    (A2.Prescribed.isSupporting_of_mem_extremeSlopes μ r₂ h₂)
    (A2.Prescribed.isSupporting_of_mem_extremeSlopes μ r₃ h₃) h₁₂ h₂₃ h₁₃

end AhlbergHoffman.A2.Faces
