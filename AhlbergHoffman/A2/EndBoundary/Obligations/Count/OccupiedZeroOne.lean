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
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.OccupiedMeasurable
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.LineShift

/-!
# The occupied event is trivial
Part IV, Sections 1 and 2.1 (a vertex is occupied if a bigeodesic visits it; all later tests take place on the invariant event that some vertex is occupied).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- **The occupied event is trivial** (Part IV, Sections 1 and 2.1). Under Assumption A2 the
event that some site is occupied, that is, visited by an injective path all of whose finite segments are geodesic, has
probability zero or one: it is measurable and invariant under every lattice shift, and `P` is ergodic for the full
translation group. -/
theorem measure_occupied_zero_or_one (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    P {ω | ∃ o, IsOccupied ω o} = 0 ∨ P {ω | ∃ o, IsOccupied ω o} = 1 := by
  have hmeas : MeasurableSet {ω : Config | ∃ o, IsOccupied ω o} := by
    have h : {ω : Config | ∃ o, IsOccupied ω o} = ⋃ o : ℤ × ℤ, {ω : Config | IsOccupied ω o} := by
      ext ω
      simp
    rw [h]
    exact MeasurableSet.iUnion fun o => measurableSet_isOccupied o
  refine hP.ergodic.2 _ hmeas fun z => ?_
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨o, ho⟩
    exact ⟨o + z, (latticeShift_line_iff ω z).2.2 o |>.1 ho⟩
  · rintro ⟨o, ho⟩
    refine ⟨o - z, ?_⟩
    rw [(latticeShift_line_iff ω z).2.2 (o - z)]
    simpa using ho

end AhlbergHoffman.A2.EndBoundary
