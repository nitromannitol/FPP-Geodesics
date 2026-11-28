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
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.LastSiteAux

/-!
# A stationary set of sites has no last site
Part IV, Section 5.3 (the events specifying the last site of a stationary set of sites on Z are disjoint and have equal probabilities, so each has probability zero), used at Part IV, Section 6 (row retained sites, dyadic cells).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- **A stationary set of sites has no last site** (Part IV, Section 5.3). Let `M ω ⊆ ℤ` be a
family of sets of sites on a row `o + ℤτ`, null-measurable for each site, such that shifting the weights by `kτ` shifts the
set by `k`. Then, almost surely, no element of `M ω` is its largest element: every nonempty `M ω` that is bounded above is
empty. -/
theorem ae_no_last_site_of_stationary (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (τ : ℤ × ℤ) (M : Config → Set ℤ) (hM : ∀ i : ℤ, NullMeasurableSet {ω | i ∈ M ω} P)
    (hcov : ∀ k : ℤ, ∀ᵐ ω ∂P, M (latticeShift (k • τ) ω) = (fun i : ℤ => i + k) ⁻¹' M ω) :
    ∀ᵐ ω ∂P, ∀ i ∈ M ω, ∃ j ∈ M ω, i < j := by
  filter_upwards [lastSiteEvent_ae_notMem P hP τ M hM hcov] with ω hω i hi
  by_contra hcon
  exact hω i ⟨hi, fun j hij hj => hcon ⟨j, hj, hij⟩⟩

end AhlbergHoffman.A2.EndBoundary
