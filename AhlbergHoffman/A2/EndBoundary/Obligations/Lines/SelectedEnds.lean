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
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.ArmEnds
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.EndCollectionFill

/-!
# The collection of the selected ends
Part IV, Section 2.1 (the collection H of both ends of all selected lines, indexed by site and sign, translation covariant).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- **The collection of the selected ends** (Part IV, Section 2.1). Given a selection of
lines as in `exists_lineSelection`, there is a measurably enumerated, translation-covariant collection of represented
ends with Busemann functions, on the invariant event that some site is occupied, whose members are exactly the two
arms of the selected lines through occupied sites (up to coalescence). -/
theorem exists_selectedEndCollection (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (q : Config → ℤ × ℤ → ℤ → ℤ × ℤ) (hqm : ∀ o k, Measurable fun ω => q ω o k)
    (hqc : ∀ ω z o k, q (latticeShift z ω) o k = q ω (o + z) k - z)
    (hql : ∀ᵐ ω ∂P, ∀ o, IsOccupied ω o → q ω o 0 = o ∧ Function.Injective (q ω o) ∧
      IsBigeodesic ω (q ω o) ∧ ∃ hq : ∀ k, grid.Adj (q ω o k) (q ω o (k + 1)), HasBlockBounds ω (q ω o) hq) :
    ∃ (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ),
      IsEndCollection (P.restrict {ω | ∃ o, IsOccupied ω o}) H B ∧
      ∀ᵐ ω ∂P, (∃ o, IsOccupied ω o) →
        (∀ i, ∃ o s, IsOccupied ω o ∧ (s = 1 ∨ s = -1) ∧
          Coalesce (H i ω 0) (fun k : ℕ => q ω o (s * k))) ∧
        ∀ o s, IsOccupied ω o → (s = 1 ∨ s = -1) → ∃ i, Coalesce (H i ω 0) (fun k : ℕ => q ω o (s * k)) := by
  obtain ⟨H₀, B₀, hHm, hBm, hHB, hcov⟩ := exists_measurable_armEnds P hP q hqm hqc hql
  exact exists_endCollection_of_armEnds P q H₀ B₀ hHm hBm
    (by
      filter_upwards [hHB] with ω hω o s ho hs
      obtain ⟨h1, h2, _, h4⟩ := hω o s ho hs
      exact ⟨h1, h2, h4⟩)
    hcov

end AhlbergHoffman.A2.EndBoundary
