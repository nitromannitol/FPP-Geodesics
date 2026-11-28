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
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Obligations.Area.FaceSupSquareBoundAux

/-!
# Comparison with a walk on one column, with the variation kept
Part II, (5.5) and Section 5.2 (eq:class-product and the sum over the faces of Q_N).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Comparison with a walk on one column, with the variation kept** (Part II, (5.5) and Section 5.2). On a metric configuration, for a family of represented ends with
Busemann functions, the sum of the face suprema over the unit faces of `Q_N` is at most the sum over the steps `x → y` of
the counterclockwise perimeter of `(R(πx, x) + 2 S) (V(x, y) + V(πx, πy))`, where `π` is the projection to the column
through the origin, `S = T(x, y) + T(πx, πy)`, `R` is the range of the Busemann values and `V` the cyclic variation of the
family. -/
theorem sum_faceSup_le_perimeter_variation {ι : Type*} (ω : Config) (hω : IsMetricConfig ω)
    (H : ι → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ι → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i)) (a : ℤ × ℤ)
    (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) (β : ℝ) (hβ : |β| ≤ 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        faceSup ω H B (axisFace a ((j : ℤ) • a + (k : ℤ) • rotZ a)) ≤
      (((squarePerimeter a N).zip ((squarePerimeter a N).rotate 1)).map fun p =>
        (busemannRange B (columnProj a β p.1) p.1 +
          2 * ENNReal.ofReal ((passageTime ω p.1 p.2 : ℝ) +
            (passageTime ω (columnProj a β p.1) (columnProj a β p.2) : ℝ))) *
        (cyclicVariation H B p.1 p.2 + cyclicVariation H B (columnProj a β p.1) (columnProj a β p.2))).sum := by
  exact faceSupSquare_main ω hω H B hH hB a ha β hβ N

end AhlbergHoffman.A2.Faces
