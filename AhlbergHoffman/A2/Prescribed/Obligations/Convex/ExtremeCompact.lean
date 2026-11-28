/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.ExtremeCompactAux

/-!
# `E_*` is compact
Part III, Section 5.1 ("E_* is compact").
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **`E_*` is compact** (Part III, Section 5.1). -/
theorem isCompact_extremeSlopes (μ : PlaneNorm) : IsCompact (extremeSlopes μ) := by
  exact (extCompact_isCompact_dualBall μ).of_isClosed_subset
    (extCompact_isClosed_extremePoints (extCompact_convex_dualBall μ)
      (extCompact_isClosed_dualBall μ))
    extremePoints_subset

end AhlbergHoffman.A2.Prescribed
