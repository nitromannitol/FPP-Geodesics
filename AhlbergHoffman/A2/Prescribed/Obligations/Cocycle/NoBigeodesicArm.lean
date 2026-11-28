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
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.A2.Prescribed.Obligations.Cocycle.NoBigeodesicArmAux

/-!
# No bigeodesic arm in an end with finite ancestor sets
Part II, Lemma 2.3 and Section 2 (lem:compactness, last assertion).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **No bigeodesic arm in an end with finite ancestor sets** (Part II, Lemma 2.3 and Section 2, last
assertion of `lem:compactness`). On a metric configuration, if a represented end has finite ancestor sets, then
neither arm of a bigeodesic, from any of its vertices, coalesces with the end. -/
theorem not_coalesce_bigeodesic_arm (ω : Config) (hω : IsMetricConfig ω) (H : ℤ × ℤ → ℕ → ℤ × ℤ)
    (hH : IsRepresentedEnd ω H) (hfin : ∀ y : ℤ × ℤ, (ancestors H y).Finite) (g : ℤ → ℤ × ℤ)
    (hg : IsBigeodesic ω g) (i : ℤ) :
    ¬ Coalesce (fun k : ℕ => g (i + k)) (H (g i)) ∧ ¬ Coalesce (fun k : ℕ => g (i - k)) (H (g i)) := by
  exact ⟨noBigeoArm_not_coalesce_forward hω hH hfin hg i, noBigeoArm_not_coalesce_backward hω hH hfin hg i⟩

end AhlbergHoffman.A2.Prescribed
