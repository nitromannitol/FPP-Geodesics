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
public import AhlbergHoffman.A2.Prescribed.Obligations.Order.OrientationLimit
public import AhlbergHoffman.A2.Prescribed.Obligations.Order.OrientationDet

/-!
# Counterclockwise ends force counterclockwise slopes
Part III, Lemma 3.1 and Sections 3 and 5.3 (lem:quad, orientation sign).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Counterclockwise ends force counterclockwise slopes** (Part III, Lemma 3.1 and Sections 3 and 5.3). For three
canonical families with pairwise distinct extreme slopes whose ends at the origin are almost surely in counterclockwise
order, the slopes are in counterclockwise order on the dual circle. This fixes the sign left open by `lem:quad`. -/
theorem slopeCCW_of_ae_endsCCW (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (G : Fin 3 → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (r : Fin 3 → Plane →L[ℝ] ℝ)
    (hr : ∀ i, r i ∈ extremeSlopes μ) (hinj : Function.Injective r)
    (hG : ∀ i, IsCanonicalFamily P (G i) (r i))
    (hE : ∀ᵐ ω ∂P, EndsCCW (G 0 ω 0) (G 1 ω 0) (G 2 ω 0)) :
    SlopeCCW (r 0) (r 1) (r 2) :=
  slopeCCW_of_det_nonneg μ (r 0) (r 1) (r 2) (hr 0) (hr 1) (hr 2)
    (fun h => by have := hinj h; exact absurd this (by decide))
    (fun h => by have := hinj h; exact absurd this (by decide))
    (fun h => by have := hinj h; exact absurd this (by decide))
    (det_nonneg_of_ae_endsCCW P hP G r hG hE)

end AhlbergHoffman.A2.Prescribed
