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
public import AhlbergHoffman.A2.PartC.BracketAux.Shift
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.LineShiftAux

/-!
# Lines, block tests and occupation are covariant under the lattice shift
Part IV, Section 2.1 (the selection q(o) and the collection are translation covariant), Part II, Section 1.2 and (1.1) (T_{theta_z omega}(x, y) = T_omega(x + z, y + z)).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.EndBoundary

/-- **Lines, block tests and occupation are covariant under the lattice shift** (Part IV, Section 2.1). For `θ_z` with `(θ_z ω)_e = ω_{e+z}`: a path `g` is a bigeodesic of `θ_z ω` iff `g + z` is a
bigeodesic of `ω`; the block test of a line `q` in `θ_z ω` is the block test of `q + z` in `ω`; and `o` is occupied in
`θ_z ω` iff `o + z` is occupied in `ω`. -/
theorem latticeShift_line_iff (ω : Config) (z : ℤ × ℤ) :
    (∀ g : ℤ → ℤ × ℤ, IsBigeodesic (latticeShift z ω) g ↔ IsBigeodesic ω (fun j => g j + z)) ∧
    (∀ (q : ℤ → ℤ × ℤ) (hq : ∀ j : ℤ, grid.Adj (q j) (q (j + 1)))
      (hq' : ∀ j : ℤ, grid.Adj (q j + z) (q (j + 1) + z)) (a b : ℤ) (M : ℝ),
      BlockTest (latticeShift z ω) q hq a b M ↔ BlockTest ω (fun j => q j + z) hq' a b M) ∧
    ∀ o : ℤ × ℤ, IsOccupied (latticeShift z ω) o ↔ IsOccupied ω (o + z) := by
  exact ⟨lineShift_isBigeodesic_iff z ω,
    fun q hq hq' a b M => lineShift_blockTest_iff z ω q hq hq' a b M,
    lineShift_isOccupied_iff z ω⟩

end AhlbergHoffman.A2.EndBoundary
