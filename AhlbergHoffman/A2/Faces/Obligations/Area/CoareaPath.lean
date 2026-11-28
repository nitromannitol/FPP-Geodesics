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
public import AhlbergHoffman.A2.Faces.Obligations.Area.CoareaPathAux

/-!
# The coarea step on one bond
Part II, Section 5.1 and (5.3) (eq:face-area, cutoff: integral of (A - t0) dJ on each linear piece).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **The coarea step on one bond** (Part II, Section 5.1 and (5.3)). For potentials dominated on the bond `xy`
(the cutoff `t₀` is arbitrary: it cancels, `∫ J~' = J y - J x`), the integral over the bond of `(Ã - t₀) dJ̃`, where `J̃ = φ̃_b - φ̃_a` and
`Ã = φ̃_a - φ̃_d` are the interpolations, equals the same interval integral as in the transition area. -/
theorem integral_stepFn_cutoff_eq (ω : Config) (φa φb φd : ℤ × ℤ → ℝ) (x y : ℤ × ℤ) (t₀ : ℝ)
    (ha : |φa x - φa y| ≤ (passageTime ω x y : ℝ)) (hb : |φb x - φb y| ≤ (passageTime ω x y : ℝ))
    (_hd : |φd x - φd y| ≤ (passageTime ω x y : ℝ)) :
    ∫ τ in (0 : ℝ)..1, (stepFn ω φa x y τ - stepFn ω φd x y τ - t₀) *
        deriv (fun τ : ℝ => stepFn ω φb x y τ - stepFn ω φa x y τ) τ =
      ∫ s in (φb x - φa x)..(φb y - φa y),
        ((if φb x - φa x ≤ φb y - φa y then min (φa x - φd x) (φb y - φd y - s)
          else min (φb x - φd x - s) (φa y - φd y)) - t₀) := by
  exact coareaPath_real (NNReal.coe_nonneg _) ha hb

end AhlbergHoffman.A2.Faces
