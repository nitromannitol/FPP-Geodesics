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
public import AhlbergHoffman.Ordinary.Obligations.Inputs.SimpleMinimizersAuxGeometry

/-!
# Simple minimizers exist

Source: Part I, Section 2 (finite passage-time balls; loop erasure gives a finite simple minimizer even with zero weights).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Simple minimizers exist** (Part I, Section 2). Under the broader law (ties and zero weights allowed), almost surely
any two sites are joined by a geodesic walk that is a path. -/
theorem ae_exists_isPath_isGeodesic (P : Measure Config) [IsProbabilityMeasure P] (_hP : BroaderLaw P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ x y : ℤ × ℤ, ∃ p : grid.Walk x y, p.IsPath ∧ IsGeodesic ω p := by
  filter_upwards [hμ] with ω hω x y
  exact SimpleMinimizersAux.exists_isPath_isGeodesic ω
    (fun x M => SimpleMinimizersAux.finite_ball hω x M) x y

end AhlbergHoffman.Ordinary
