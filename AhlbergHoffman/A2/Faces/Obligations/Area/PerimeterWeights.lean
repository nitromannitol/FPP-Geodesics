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
public import AhlbergHoffman.A2.Statements.Main.MovingRoots
public import AhlbergHoffman.A2.Shape.Moments
public import AhlbergHoffman.A2.Faces.Obligations.Area.PerimeterWeightsAux

/-!
# Passage times of unit steps
Part II, Section 5.2 and (5.8) (eq:boxshape for unit steps; bounded expectation of the perimeter sum by stationarity and integrability of neighbouring distances). The consumer uses A = 3: the projected sites of the perimeter of Q_N satisfy |pi x| <= 2N + 1 <= 3N.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Passage times of unit steps** (Part II, Section 5.2). Under Assumption A2, the passage time of
every unit step is integrable with a mean bounded uniformly in the step, and almost surely, for every fixed `A` and
`ε > 0`, all unit steps inside the box `K_{AN}` have passage time at most `ε N` for large `N`. -/
theorem perimeter_passageTimes (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    (∃ C : ℝ, ∀ x y : ℤ × ℤ, grid.Adj x y →
        Integrable (fun ω => (passageTime ω x y : ℝ)) P ∧ ∫ ω, (passageTime ω x y : ℝ) ∂P ≤ C) ∧
      ∀ᵐ ω ∂P, ∀ (A : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ x y : ℤ × ℤ, grid.Adj x y →
        max |x.1| |x.2| ≤ (A * N : ℕ) → max |y.1| |y.2| ≤ (A * N : ℕ) →
          (passageTime ω x y : ℝ) ≤ ε * N := by
  exact ⟨perimeterWeightsAux_exists_bound P hP, perimeterWeightsAux_part_two P hP⟩

end AhlbergHoffman.A2.Faces
