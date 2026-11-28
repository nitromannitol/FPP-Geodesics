/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Prescribed.Obligations.Exclusion.SingleEndFamilyAux

/-!
# A collection with a single end is a coalescing family
Part III, Section 4.1 ("two representatives at one root coincide up to a common tail vertex by finite uniqueness, and coincide thereafter by the choice of that vertex"), Part III, Section 4.2.
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **A collection with a single end is a coalescing family** (Part III, Sections 4.1 and 4.2). If, almost
surely, all members of a measurably enumerated covariant collection of represented ends coalesce, then the member `H 0`
is a covariant coalescing family and almost surely every member equals it at every root. -/
theorem isCoalescingFamily_of_endCollection_coalesce (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hHB : IsEndCollection P H B) (hco : ∀ᵐ ω ∂P, ∀ i j : ℕ, Coalesce (H i ω 0) (H j ω 0)) :
    IsCoalescingFamily P (H 0) ∧ ∀ᵐ ω ∂P, ∀ (i : ℕ) (x : ℤ × ℤ), H i ω x = H 0 ω x := by
  have hall := singleEndFamily_ae_eq P hP H B hHB hco
  refine ⟨⟨hHB.1 0, ?_, singleEndFamily_covariant P hP H B hHB hall, ?_⟩, hall⟩
  · filter_upwards [hHB.2.2.1] with ω hω x using ((hω 0).1.1 x)
  · filter_upwards [hHB.2.2.1] with ω hω x y using ((hω 0).1.2 x y)

end AhlbergHoffman.A2.Prescribed
