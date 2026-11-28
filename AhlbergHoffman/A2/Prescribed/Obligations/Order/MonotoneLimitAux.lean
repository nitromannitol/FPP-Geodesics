/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Obligations.Uniqueness.FixedSlope
public import AhlbergHoffman.A2.Prescribed.Obligations.Cocycle.CanonicalAllRoots

/-!
# Versions of a canonical family of an extreme slope agree

Helper for `monotone_limit_extreme`: two canonical families of the same extreme slope agree almost surely
at every root (the uniqueness for a fixed slope, applied to the rays of the second family, whose
Busemann functions are linear to the slope at every root).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- Two canonical families of the same extreme slope agree almost surely at every root. -/
theorem monotoneLimit_ae_eq_of_canonical (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (r : Plane →L[ℝ] ℝ)
    (hr : r ∈ extremeSlopes μ) (G G' : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : IsCanonicalFamily P G r) (hG' : IsCanonicalFamily P G' r) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, G' ω x = G ω x := by
  filter_upwards [fixed_slope_uniqueness_extreme P hP μ hμ r hr G hG, hG'.1.2.1,
    isCanonicalFamily_busemannLinearTo P G' r hG'] with ω h1 h2 h3 x
  exact h1 x (G' ω x) (h2 x) (h3 x)

end AhlbergHoffman.A2.Prescribed
