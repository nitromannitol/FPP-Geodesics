/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.GapOutsideAux

/-!
# A gap of `E_*` leaves another extreme point outside its closed arc
Part III, Section 5.3 ("take every q in Q outside that closed arc").
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **A gap of `E_*` leaves another extreme point outside its closed arc** (Part III, Section 5.3). For every
component `(a, b)` of the complement of `E_*` in the dual circle there is an extreme slope `q ≠ a, b`, and then `q` is not
strictly counterclockwise between `a` and `b`. -/
theorem exists_extremeSlope_outside_gap (μ : PlaneNorm) (a b : Plane →L[ℝ] ℝ)
    (hab : IsGap (extremeSlopes μ) a b) :
    ∃ q ∈ extremeSlopes μ, q ≠ a ∧ q ≠ b ∧ ¬ SlopeCCW a q b := by
  obtain ⟨q, hq, hqa, hqb⟩ := gapOutside_exists_extremeSlope_ne μ a b
  exact ⟨q, hq, hqa, hqb, hab.2.2.2 q hq⟩

end AhlbergHoffman.A2.Prescribed
