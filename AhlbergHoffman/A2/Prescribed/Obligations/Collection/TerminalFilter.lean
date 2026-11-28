/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCoalescingFamily
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Prescribed.Core.DeletedDistance
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.A2.Statements.OtherEdges
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.TerminalFilterAux

/-!
# Basic properties of the terminal filter
Part III, Section 2 (lem:collection: "translating these sets by a fixed lattice vector gives the same filter").
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.Prescribed

/-- **Basic properties of the terminal filter** (Part III, Section 2). For a nonempty set `U` of
unit directions the filter `z → U` is nontrivial, escapes every finite set, and is invariant under translation by a
fixed lattice vector (translating the tails gives the same filter). -/
theorem terminalFilter_basic (U : Set Plane) (hUne : U.Nonempty) (hU1 : ∀ u ∈ U, ‖u‖ = 1) :
    (terminalFilter U).NeBot ∧ terminalFilter U ≤ cofinite ∧
      ∀ w : ℤ × ℤ, Filter.map (fun z : ℤ × ℤ => z + w) (terminalFilter U) = terminalFilter U := by
  obtain ⟨u, hu⟩ := hUne
  refine ⟨?_, termFilterAux_le_cofinite U, termFilterAux_map_add_eq U⟩
  exact (terminalFilter_hasBasis U).neBot_iff.2 fun {j} _ =>
    termFilterAux_tail_nonempty U hu (hU1 u hu) j

end AhlbergHoffman.A2.Prescribed
