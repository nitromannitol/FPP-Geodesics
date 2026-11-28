/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BiDir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Infra.Shape.Lattice
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.R413.Chunk.Path
public import AhlbergHoffman.Ordinary.Obligations.BothArms.BranchingProbabilityBoundAuxMain

/-!
# The branching bound (10.1)

Source: Part I, Section 10 ((10.1): (2n+1)^2 P(0 is a branching vertex) ≤ 16n(2⌈R⌉+1)^2 + (16n)^2 α_R; retained endpoints, translation, stationarity).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The branching bound (10.1)** (Part I, Section 10). Under A1, for `n ≥ 1` and every `R`,
`(2n + 1)² P(0 is a branching vertex) ≤ 16 n (2R + 1)² + (16 n)² α_R`, where `α_R` is the supremum over terminals
`|z| ≥ R` of the probability that some start `|b| ≥ R` has `0` on a geodesic to `z` (zero excess through `0`). -/
theorem branching_probability_bound (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (n R : ℕ) (hn : 1 ≤ n) :
    (((2 * n + 1) ^ 2 : ℕ) : ℝ≥0∞) * P {ω : Config | ∃ p q : ℤ → ℤ × ℤ, Function.Injective p ∧ IsBigeodesic ω p ∧
      Function.Injective q ∧ IsBigeodesic ω q ∧ p 0 = 0 ∧ q 0 = 0 ∧ (∀ i : ℤ, i ≤ 0 → p i = q i) ∧
      p 1 ≠ q 1} ≤
      ((16 * n * (2 * R + 1) ^ 2 : ℕ) : ℝ≥0∞) + (((16 * n) ^ 2 : ℕ) : ℝ≥0∞) *
        ⨆ z ∈ {z : ℤ × ℤ | (R : ℝ) ≤ ‖toPlane z‖},
          P {ω : Config | ∃ b : ℤ × ℤ, (R : ℝ) ≤ ‖toPlane b‖ ∧ passExcess ω 0 b z ≤ 0} := by
  exact BranchingProbabilityBoundAux.branching_bound P hP n R hn

end AhlbergHoffman.Ordinary
