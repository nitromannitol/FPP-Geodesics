/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.R418.Basic.Cocycle
public import AhlbergHoffman.A2.PartA.Obligations.Cocycle
public import AhlbergHoffman.A2.Faces.Obligations.Calibration.BusemannField

/-!
# Slope of a coalescing family
Part II, Lemma 2.2 and Section 2 (lem:cocycle applied to the Busemann field of a coalescing family).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Slope of a coalescing family** (Part II, Lemma 2.2 and Section 2, `lem:cocycle`). Every covariant
coalescing family is canonical for some linear form: its Busemann function has a deterministic linear asymptote. -/
theorem isCoalescingFamily_isCanonical (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hG : IsCoalescingFamily P G) :
    ∃ r : Plane →L[ℝ] ℝ, IsCanonicalFamily P G r := by
  obtain ⟨b, hbm, hbBus, hbcov⟩ := Faces.exists_busemann_field P hP G hG
  obtain ⟨r, hAsym, -⟩ := PartA.exists_slope_of_environmental P hP hbm hbcov
    (hbBus.mono fun ω h => isCocycle_of_isBusemann h)
    (hbBus.mono fun ω h => isDominated_of_isBusemann h)
  refine ⟨r, hG, ?_⟩
  filter_upwards [hbBus, hAsym] with ω h1 h2
  exact R418.busemannLinearTo_iff.mpr ⟨b ω, h1, h2⟩

end AhlbergHoffman.A2.Prescribed
