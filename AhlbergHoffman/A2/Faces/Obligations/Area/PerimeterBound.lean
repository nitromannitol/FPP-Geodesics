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
public import AhlbergHoffman.A2.Faces.Obligations.Area.PerimeterBoundAuxMain

/-!
# The face suprema are controlled by the perimeter
Part II, (5.7) and Section 5.2 (the sum over the faces of Q_N of H_F is at most 4 max(R + 2S) sum S).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **The face suprema are controlled by the perimeter** (Part II, Section 5.2). On a metric
configuration, for a collection of represented ends, the sum over the unit faces of the square `Q_N` of the face
suprema `H_F` is at most `4 sup (R(πx, x) + 2 S_{xy}) · Σ S_{xy}`, the sup and the sum being over the steps `xy`
of the perimeter, with `S_{xy} = T(x, y) + T(πx, πy)`. -/
theorem sum_faceSup_le_perimeter (ω : Config) (hω : IsMetricConfig ω) {ι : Type*}
    (H : ι → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ι → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (a : ℤ × ℤ) (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) (β : ℝ)
    (hβ : |β| ≤ 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        faceSup ω H B (axisFace a ((j : ℤ) • a + (k : ℤ) • rotZ a)) ≤
      4 * (⨆ p ∈ (squarePerimeter a N).zip ((squarePerimeter a N).rotate 1),
          (busemannRange B (columnProj a β p.1) p.1 + 2 * ENNReal.ofReal
            ((passageTime ω p.1 p.2 : ℝ) +
              (passageTime ω (columnProj a β p.1) (columnProj a β p.2) : ℝ)))) *
        (((squarePerimeter a N).zip ((squarePerimeter a N).rotate 1)).map fun p =>
          ENNReal.ofReal ((passageTime ω p.1 p.2 : ℝ) +
            (passageTime ω (columnProj a β p.1) (columnProj a β p.2) : ℝ))).sum := by
  exact perimBound_main ω hω H B hH hB a ha β hβ N

end AhlbergHoffman.A2.Faces
