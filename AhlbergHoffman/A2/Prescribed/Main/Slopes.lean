/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Obligations.AllRays.SlopeSetEq
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.ExtremeCompact

/-!
# The slope set and canonical families

Consequences of `slopeSet P = E_*` (`slopeSet_eq_extremeSlopes`) used by several of the statements of this directory.
-/

public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.Prescribed.Main

/-- The slope of a canonical family is an extreme point of the dual ball. -/
theorem mem_extremeSlopes_of_isCanonicalFamily (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {r : Plane →L[ℝ] ℝ} (hG : IsCanonicalFamily P G r) : r ∈ extremeSlopes μ := by
  rw [← Prescribed.slopeSet_eq_extremeSlopes P hP μ hμ]
  exact ⟨G, hG⟩

/-- Every extreme point of the dual ball is the slope of a canonical family. -/
theorem exists_isCanonicalFamily_of_mem_extremeSlopes (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) {r : Plane →L[ℝ] ℝ}
    (hr : r ∈ extremeSlopes μ) : ∃ G : Config → ℤ × ℤ → ℕ → ℤ × ℤ, IsCanonicalFamily P G r := by
  rw [← Prescribed.slopeSet_eq_extremeSlopes P hP μ hμ] at hr
  exact hr

/-- The set of extreme points of the dual ball is closed. -/
theorem isClosed_extremeSlopes (μ : PlaneNorm) : IsClosed (extremeSlopes μ) :=
  (Prescribed.isCompact_extremeSlopes μ).isClosed

end AhlbergHoffman.A2.Prescribed.Main
