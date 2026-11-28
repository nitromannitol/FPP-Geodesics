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
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.ArmEventsAux

/-!
# Borel tests for the arms
Part IV, Section 3 (Borel tests for group membership: angular-sequence convergence, direction tests, shared tails).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- **Borel tests for the arms** (Part IV, Section 3). For a measurable family of paths
`g ω`, the events that the set of accumulation directions of `g ω` is the singleton `{u}`, that the Busemann function
of `g ω` exists and is asymptotically linear to a given form `r`, and that `g ω` coalesces with another measurable family
of paths, are measurable. -/
theorem measurableSet_arm_events (g : Config → ℕ → ℤ × ℤ) (hg : ∀ k, Measurable fun ω => g ω k) :
    (∀ u : Plane, MeasurableSet {ω | dir (g ω) = {u}}) ∧
    (∀ r : Plane →L[ℝ] ℝ, MeasurableSet {ω | BusemannLinearTo ω (g ω) r}) ∧
    ∀ h : Config → ℕ → ℤ × ℤ, (∀ k, Measurable fun ω => h ω k) →
      MeasurableSet {ω | Coalesce (g ω) (h ω)} := by
  exact ⟨armEvents_measurableSet_dir_eq hg, armEvents_measurableSet_busemannLinearTo hg,
    fun _ hh => armEvents_measurableSet_coalesce hg hh⟩

end AhlbergHoffman.A2.EndBoundary
