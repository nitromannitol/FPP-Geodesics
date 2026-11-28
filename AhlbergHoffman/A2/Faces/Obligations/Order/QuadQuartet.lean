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
public import AhlbergHoffman.A2.Faces.Obligations.Order.QuadSeparation
public import AhlbergHoffman.A2.Faces.Obligations.Order.QuadQuartetAux

/-!
# Quartets: the end order and the slope order have the same opposite pairs
Part III, Section 3 (lem:quad: evaluation limits, alternation contradiction, quartet agreement).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Quartets: the end order and the slope order have the same opposite pairs** (Part III, Section 3). On a metric configuration, let four geodesic rays have Busemann functions linear to four
distinct extreme slopes, and let their ends be in counterclockwise order `1, 2, 3, 4`. Then the slopes are in
counterclockwise order `1, 2, 3, 4` or `1, 4, 3, 2` on the dual circle. -/
theorem slopeCCW_quartet_of_endsCCW (μ : PlaneNorm) (ω : Config) (hω : IsMetricConfig ω)
    (g : Fin 4 → ℕ → ℤ × ℤ) (r : Fin 4 → Plane →L[ℝ] ℝ) (hg : ∀ i, g i ∈ rays ω (g i 0))
    (hr : ∀ i, r i ∈ extremeSlopes μ) (hlin : ∀ i, BusemannLinearTo ω (g i) (r i))
    (hinj : Function.Injective r) (h012 : EndsCCW (g 0) (g 1) (g 2)) (h023 : EndsCCW (g 0) (g 2) (g 3)) :
    (SlopeCCW (r 0) (r 1) (r 2) ∧ SlopeCCW (r 0) (r 2) (r 3)) ∨
      (SlopeCCW (r 0) (r 3) (r 2) ∧ SlopeCCW (r 0) (r 2) (r 1)) := by
  by_contra hcon
  obtain ⟨v, c, hvc⟩ := exists_separating_vector_of_extreme_quartet μ (r 0) (r 1) (r 2) (r 3)
    (hr 0) (hr 1) (hr 2) (hr 3) (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
    (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide)) hcon
  exact quadQuartet_false_of_separating hω (hg 0) (hg 1) (hg 2) (hg 3) h012 h023 (hlin 0) (hlin 1)
    (hlin 2) (hlin 3) hvc

end AhlbergHoffman.A2.Faces
