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
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.CoalescingArmsAux

/-!
# A pair of ends determines the geometric line
Part IV, Section 5.3 (an ordered pair of ends determines at most one geometric line, since finite uniqueness fixes the segment between every two sufficiently remote common vertices on its two tails; each ordered pair of groups contains at most four geometric lines).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- **A pair of ends determines the geometric line** (Part IV, Section 5.3). On a metric
configuration, if the forward arms of two bigeodesics coalesce and their backward arms coalesce, the two bigeodesics have
the same range. -/
theorem range_eq_of_coalescing_arms (ω : Config) (hω : IsMetricConfig ω) (q q' : ℤ → ℤ × ℤ)
    (hbi : IsBigeodesic ω q) (hbi' : IsBigeodesic ω q')
    (hf : Coalesce (fun k : ℕ => q k) (fun k : ℕ => q' k))
    (hb : Coalesce (fun k : ℕ => q (-(k : ℤ))) (fun k : ℕ => q' (-(k : ℤ)))) :
    Set.range q = Set.range q' := by
  exact Set.Subset.antisymm (coalescingArms_range_subset hω hbi hbi' hf hb)
    (coalescingArms_range_subset hω hbi' hbi (coalescingArms_coalesce_symm hf)
      (coalescingArms_coalesce_symm hb))

end AhlbergHoffman.A2.EndBoundary
