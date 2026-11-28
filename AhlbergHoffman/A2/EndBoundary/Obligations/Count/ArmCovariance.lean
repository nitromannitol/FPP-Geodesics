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
public import AhlbergHoffman.A2.PartA.CommonDirAux
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.ArmCovarianceAux

/-!
# Group membership is invariant under translations and coalescence
Part IV, Sections 2.1 and 3 (shared tails and root translations preserve group membership; translation permutes the indices of the collection).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- **Group membership is invariant under translations and coalescence** (Part IV, Sections 2.1 and 3). For a lattice shift `z`: subtracting `z` from a path escaping every finite set does not change its set of
accumulation directions; Busemann-linearity to a form `r` is the same for `g` and `g - z` under the shifted weights; and
coalescing paths have the same accumulation directions and are Busemann-linear to the same forms. -/
theorem arm_properties_latticeShift (ω : Config) (z : ℤ × ℤ) :
    (∀ g : ℕ → ℤ × ℤ, Tendsto g atTop cofinite → dir (fun k => g k - z) = dir g) ∧
    (∀ (g : ℕ → ℤ × ℤ) (r : Plane →L[ℝ] ℝ),
      BusemannLinearTo (latticeShift z ω) (fun k => g k - z) r ↔ BusemannLinearTo ω g r) ∧
    (∀ g h : ℕ → ℤ × ℤ, Coalesce g h → dir g = dir h) ∧
    (∀ (g h : ℕ → ℤ × ℤ) (r : Plane →L[ℝ] ℝ), Coalesce g h →
      (BusemannLinearTo ω g r ↔ BusemannLinearTo ω h r)) := by
  refine ⟨fun g hg => ?_, fun g r => armCov_busemannLinearTo_shift_iff ω z g r,
    fun g h hc => PartA.dir_eq_of_coalesce hc, fun g h r hc => ?_⟩
  · exact PartA.dir_eq_of_sub_of_escape z (Shape.tendsto_norm_toPlane_cofinite.comp hg)
  · exact ⟨armCov_busemannLinearTo_of_coalesce hc,
      armCov_busemannLinearTo_of_coalesce (armCov_coalesce_symm hc)⟩

end AhlbergHoffman.A2.EndBoundary
