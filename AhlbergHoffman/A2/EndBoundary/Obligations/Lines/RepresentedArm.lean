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
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.RepresentedArmAux

/-!
# Both arms of a line with block bounds are represented ends
Part IV, Section 2.1 (the paragraph after lem:oneblock: simultaneous representation at every vertex).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- **Both arms of a line with block bounds are represented ends** (Part IV, Section 2.1).
On a metric configuration, let `q` be an injective bigeodesic with the block bounds of `lem:oneblock`. For each sign
`s = ±1` there is a represented end `H` whose representative from every site `y` is the limit of the prefixes of the
geodesics from `y` to `q (s j)`, and whose representative from `q 0` is the arm `k ↦ q (s k)` itself. -/
theorem exists_representedEnd_of_hasBlockBounds (ω : Config) (hω : IsMetricConfig ω) (q : ℤ → ℤ × ℤ)
    (hinj : Function.Injective q) (hbi : IsBigeodesic ω q) (hq : ∀ k, grid.Adj (q k) (q (k + 1)))
    (hbb : HasBlockBounds ω q hq) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ∃ H : ℤ × ℤ → ℕ → ℤ × ℤ, IsRepresentedEnd ω H ∧ H (q 0) = (fun k : ℕ => q (s * k)) ∧
      ∀ y, IsGeodesicPrefixLimit ω y (fun j : ℕ => q (s * j)) (H y) := by
  exact representedArm_exists ω hω q hinj hbi hq hbb s hs

end AhlbergHoffman.A2.EndBoundary
