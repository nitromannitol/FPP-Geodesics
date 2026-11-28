/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Obligations.Interpolation.BondSwap
public import AhlbergHoffman.A2.Faces.Obligations.Area.InteriorCancelAux

/-!
# Interior bonds cancel over `Q_N`
Part II, Section 5.2 (summing the integrals over unit faces cancels interior bonds).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Interior bonds cancel over `Q_N`** (Part II, Section 5.2). For all potentials `f, g` and a signed
coordinate unit vector `a`, the sum of the closed integrals `∮ f dg` over the unit faces of the square
`Q_N = {j a + k Rot a : 0 ≤ j, k ≤ N}` is the closed integral over its counterclockwise perimeter. -/
theorem sum_loopIntegral_axisFace (ω : Config) (f g : ℤ × ℤ → ℝ) (a : ℤ × ℤ)
    (_ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) (N : ℕ) :
    ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        loopIntegral ω f g (axisFace a ((j : ℤ) • a + (k : ℤ) • rotZ a)) =
      loopIntegral ω f g (squarePerimeter a N) := by
  exact interiorCancel_main (fun x y => bondIntegral ω f g x y)
    (fun x y => bondIntegral_swap ω f g x y) a N

end AhlbergHoffman.A2.Faces
