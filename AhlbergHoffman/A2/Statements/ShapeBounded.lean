/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.TimeConstant
public import AhlbergHoffman.Statements.ToPlane

/-!
# A2 (iii): the limit shape is bounded

A2 statement-surface definition. Source: AH-tex 386 ("the asymptotic shape $\ball$ is bounded"),
with $\ball = \{x : μ(x) ≤ 1\}$ for the homogeneous extension of the time constant (AH-tex
453); A2-tex 91. See `docs/A2-SHAPE-SURFACE.md`.

Reading: the time constant is bounded below by a positive multiple of the Euclidean norm on `ℤ²`.
Under translation invariance and integrability the time constant extends to a seminorm `μ` on
`ℝ²` (homogeneous, subadditive, symmetric, `μ ≤ C |·|`), and then `{μ ≤ 1}` is bounded iff
`μ(x) > 0` for `x ≠ 0` iff `μ ≥ c |·|` on `ℝ²` for some `c > 0` (compactness of the unit
circle) iff the same holds on `ℤ²` (homogeneity on `ℚ²` and continuity).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

/-- **A2 (iii)**: `c |z| ≤ μ(z)` on `ℤ²` for some `c > 0` (the limit shape is bounded). -/
def IsShapeBounded (P : Measure Config) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ z : ℤ × ℤ, c * ‖toPlane z‖ ≤ timeConstant P z

end AhlbergHoffman.A2
