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
public import AhlbergHoffman.A2.Prescribed.Obligations.Order.OrientationLimitAuxMain

/-!
# The determinant of the slopes is nonnegative when the ends are counterclockwise
Part III, Lemma 3.1 and Sections 3 and 5.3 (lem:quad, orientation sign: the sum of (5.4) over the faces of [0, N]^2 is nonnegative, equals N^2 det + o_P(N^2)).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **The determinant of the slopes is nonnegative when the ends are counterclockwise** (Part III, Lemma 3.1 and Sections 3 and 5.3). If three
canonical families have, almost surely, their ends in counterclockwise order at the origin, then the determinant of
`(n₁ - n₀, n₂ - n₀)` of their slopes is nonnegative: the sum over the faces of `[0, N]²` of the three-colour areas is
nonnegative and equals `N²` times this determinant up to `o_P(N²)`. -/
theorem det_nonneg_of_ae_endsCCW (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (G : Fin 3 → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (r : Fin 3 → Plane →L[ℝ] ℝ)
    (hG : ∀ i, IsCanonicalFamily P (G i) (r i))
    (hE : ∀ᵐ ω ∂P, EndsCCW (G 0 ω 0) (G 1 ω 0) (G 2 ω 0)) :
    0 ≤ (r 1 (toPlane (1, 0)) - r 0 (toPlane (1, 0))) * (r 2 (toPlane (0, 1)) - r 0 (toPlane (0, 1))) -
      (r 1 (toPlane (0, 1)) - r 0 (toPlane (0, 1))) * (r 2 (toPlane (1, 0)) - r 0 (toPlane (1, 0))) :=
  orientDet_nonneg_of_ae_endsCCW P hP G r hG hE

end AhlbergHoffman.A2.Prescribed
