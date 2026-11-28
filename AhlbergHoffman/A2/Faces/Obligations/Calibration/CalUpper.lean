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

/-!
# Equation `eq:cal-upper`
Part II, Section 2 and (2.5) (eq:cal-upper).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **Equation `eq:cal-upper`** (Part II, Section 2 and (2.5)). If a dominated additive cocycle `b`
calibrates a ray `g` from `x`, the Busemann function of `g` is bounded above by `b` from `x`. -/
theorem isBusemann_le_of_calibrates (ω : Config) (b : ℤ × ℤ → ℤ × ℤ → ℝ) (hb : IsCocycle b)
    (hdom : IsDominated ω b) (x : ℤ × ℤ) (g : ℕ → ℤ × ℤ) (hg : g ∈ rays ω x) (hcal : Calibrates ω b g)
    (B : ℤ × ℤ → ℤ × ℤ → ℝ) (hB : IsBusemann ω g B) : ∀ y : ℤ × ℤ, B x y ≤ b x y := by
  intro y
  refine le_of_tendsto (hB x y) (Eventually.of_forall fun k => ?_)
  have hx0 : g 0 = x := hg.1
  have hcalk : b x (g k) = (passageTime ω x (g k) : ℝ) := by
    simpa [hx0] using hcal 0 k (Nat.zero_le k)
  have hsplit : b x (g k) = b x y + b y (g k) := hb x y (g k)
  have hyk : b y (g k) ≤ (passageTime ω y (g k) : ℝ) :=
    (le_abs_self _).trans (hdom y (g k))
  linarith

end AhlbergHoffman.A2.Faces
