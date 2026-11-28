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
public import AhlbergHoffman.A2.Statements.OtherEdges
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.ArmEndsAuxMain

/-!
# Measurable covariant representatives of both ends of every selected line
Part IV, Section 2.1 (representatives of both ends of each selected line, "Borel by the eventual prefix tests", covariance of the indexed collection).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.EndBoundary

/-- **Measurable covariant representatives of both ends of every selected line** (Part IV, Section 2.1). Given a selection of lines as in `exists_lineSelection`, there are Borel representatives
`H o s ω` (from every vertex) and Busemann functions `B o s ω` of the arm `k ↦ q ω o (s k)` for each site `o` and sign
`s = ±1`, almost surely represented ends at every occupied `o`, coalescing with the arm, and translation covariant. -/
theorem exists_measurable_armEnds (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (q : Config → ℤ × ℤ → ℤ → ℤ × ℤ) (hqm : ∀ o k, Measurable fun ω => q ω o k)
    (hqc : ∀ ω z o k, q (latticeShift z ω) o k = q ω (o + z) k - z)
    (hql : ∀ᵐ ω ∂P, ∀ o, IsOccupied ω o → q ω o 0 = o ∧ Function.Injective (q ω o) ∧
      IsBigeodesic ω (q ω o) ∧ ∃ hq : ∀ k, grid.Adj (q ω o k) (q ω o (k + 1)), HasBlockBounds ω (q ω o) hq) :
    ∃ (H : ℤ × ℤ → ℤ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ℤ × ℤ → ℤ → Config → ℤ × ℤ → ℤ × ℤ → ℝ),
      (∀ o s y k, Measurable fun ω => H o s ω y k) ∧ (∀ o s x y, Measurable fun ω => B o s ω x y) ∧
      (∀ᵐ ω ∂P, ∀ (o : ℤ × ℤ) (s : ℤ), IsOccupied ω o → (s = 1 ∨ s = -1) →
        IsRepresentedEnd ω (H o s ω) ∧ IsBusemann ω (H o s ω 0) (B o s ω) ∧
        IsBusemann ω (fun k : ℕ => q ω o (s * k)) (B o s ω) ∧
        Coalesce (H o s ω 0) (fun k : ℕ => q ω o (s * k))) ∧
      ∀ᵐ ω ∂P, ∀ (z o : ℤ × ℤ) (s : ℤ), IsOccupied ω (o + z) → (s = 1 ∨ s = -1) →
        (∀ x k, H o s (latticeShift z ω) x k = H (o + z) s ω (x + z) k - z) ∧
        ∀ x y, B o s (latticeShift z ω) x y = B (o + z) s ω (x + z) (y + z) := by
  exact armEndsAux_exists P hP q hqm hqc hql

end AhlbergHoffman.A2.EndBoundary
