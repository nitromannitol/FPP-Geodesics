/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Common

/-!
# The level base space, its window and measure, and the marked shift
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- Configurations, parameters and levels. -/
abbrev LevelBase := Config × (ℝ × ℝ)

/-- Parameters strictly inside the variation interval. -/
def levelWindow (L : Config → ℝ) : Set LevelBase :=
  {p | 0 < p.2.1 ∧ p.2.1 < L p.1}

/-- The level measure: `P` times Lebesgue measure in the parameter and the level, on the window. -/
noncomputable def levelMeasure (P : Measure Config) (L : Config → ℝ) : Measure LevelBase :=
  Measure.restrict (P.prod (volume.prod volume)) (levelWindow L)

/-- The marked shift. A vanishing speed divides to the fixed default `0`. -/
noncomputable def markedShift (L : Config → ℝ) (B : Config → ℝ → Cocycle) (z : Vertex) :
    LevelBase → LevelBase :=
  fun p => (latticeShift z p.1, (rParam L B p.1 z p.2.1,
    (p.2.2 - Profile B p.1 p.2.1 z) / mShift B p.1 z p.2.1))

end AhlbergHoffman.A2.PartB.CornerFlux
