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
public import AhlbergHoffman.A2.PartB.GapSetAux.B07Dir
public import AhlbergHoffman.A2.PartA.CommonDirAux

/-!
# Direction sets are invariant under coalescence and translation
Part II, (2.5) (connected limit set of an escaping path), Part III, Section 2 (deterministic direction set: coalescence makes the direction set root-independent, covariance makes it translation invariant).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Direction sets are invariant under coalescence and translation** (Part II, (2.5); Part III, Section 2). On a metric configuration, for a ray `g` from `x`: the direction set of the translate `k ↦ g k - w` is that
of `g`, and every path `h` that coalesces with `g` has the same direction set. -/
theorem dir_sub_const_and_dir_eq_of_coalesce (ω : Config) (hω : IsMetricConfig ω) (x : ℤ × ℤ)
    (g : ℕ → ℤ × ℤ) (hg : g ∈ rays ω x) :
    (∀ w : ℤ × ℤ, dir (fun k => g k - w) = dir g) ∧
      ∀ h : ℕ → ℤ × ℤ, Coalesce g h → dir g = dir h := by
  refine ⟨fun w => ?_, fun h hc => AhlbergHoffman.A2.PartA.dir_eq_of_coalesce hc⟩
  simpa only [sub_eq_add_neg] using
    AhlbergHoffman.A2.PartB.B07.dir_add_eq hω hg (-w)

end AhlbergHoffman.A2.Prescribed
