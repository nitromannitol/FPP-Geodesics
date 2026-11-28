/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Main.Slopes
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem
public import AhlbergHoffman.A2.Prescribed.Obligations.Uniqueness.FixedSlope

/-!
# Proof of `AhlbergHoffman.A2.fixed_slope_uniqueness`

The statement is the same as that of `AhlbergHoffman/A2/Surface/Main/FixedSlopeUniqueness.lean`. The proof assembles the lemmas of this development.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.Prescribed.Main

/-- **Theorem 6.1, fixed-slope uniqueness**. Under A2, for a countable set `S`
of slopes with canonical families `G r` (`r ∈ S`), almost surely every ray `g` from any root `v`
that is Busemann-linear to some `r ∈ S` equals `G_r(v)`. -/
theorem fixed_slope_uniqueness (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (S : Set (Plane →L[ℝ] ℝ)) (hS : S.Countable)
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ r ∈ S, IsCanonicalFamily P (G r) r) :
    ∀ᵐ ω ∂P, ∀ r ∈ S, ∀ v : ℤ × ℤ, ∀ g ∈ rays ω v, BusemannLinearTo ω g r → g = G r ω v :=
  by
  obtain ⟨μ, hμ, -, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  have h : ∀ r ∈ S, ∀ᵐ ω ∂P, ∀ v : ℤ × ℤ, ∀ g ∈ rays ω v, BusemannLinearTo ω g r → g = G r ω v :=
    fun r hr => Prescribed.fixed_slope_uniqueness_extreme P hP μ hμ r
      (mem_extremeSlopes_of_isCanonicalFamily P hP μ hμ (hG r hr)) (G r) (hG r hr)
  filter_upwards [(ae_ball_iff hS).2 h] with ω hω r hr v g hg hlin
  exact hω r hr v g hg hlin

end AhlbergHoffman.A2.Prescribed.Main
