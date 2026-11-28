/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Data.Set.Countable
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.PartA

/-!
# Proof of `AhlbergHoffman.A2.fixed_slope_uniqueness`

`PartA.ae_fixed_slope_unique` for each slope of `S`, on one event for the countable set `S`.
-/

public section

open MeasureTheory

namespace AhlbergHoffman.A2.Providers.FixedSlopeUniqueness

/-- **Fixed-slope uniqueness.** Under A2, for a countable set `S`
of slopes with canonical families `G r` (`r ∈ S`), almost surely every ray `g` from any root `v`
that is Busemann-linear to some `r ∈ S` equals `G_r(v)`. -/
theorem fixed_slope_uniqueness (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (S : Set (Plane →L[ℝ] ℝ)) (hS : S.Countable)
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ r ∈ S, IsCanonicalFamily P (G r) r) :
    ∀ᵐ ω ∂P, ∀ r ∈ S, ∀ v : ℤ × ℤ, ∀ g ∈ rays ω v, BusemannLinearTo ω g r → g = G r ω v :=
  by
    rw [ae_ball_iff hS]
    intro r hr
    filter_upwards [PartA.ae_fixed_slope_unique P hP (hG r hr)] with ω hω v g hg hlin
    exact (hω v).2 g hg hlin

end AhlbergHoffman.A2.Providers.FixedSlopeUniqueness
