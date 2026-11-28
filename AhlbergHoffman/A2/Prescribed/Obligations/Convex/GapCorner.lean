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
public import AhlbergHoffman.A2.PartA.GapCornerAuxMain
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.ExtremeSupporting
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.FaceExtreme

/-!
# Gaps of `E_*` are open supporting segments
Part III, Section 5.1 (complementary arcs of E_* are relative interiors of nontrivial supporting segments).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Gaps of `E_*` are open supporting segments** (Part III, Section 5.1). If `a, b` is a gap of the set
of extreme points (no extreme point strictly counterclockwise between them), there is a corner `p` such that every
supporting form strictly between `a` and `b` is a nonextreme point of `I_p`. -/
theorem gap_extremeSlopes_supportSet (μ : PlaneNorm) (a b : Plane →L[ℝ] ℝ)
    (hab : IsGap (extremeSlopes μ) a b) :
    ∃ p : Plane, μ.1 p = 1 ∧ (supportSet μ p).Nontrivial ∧
      ∀ r : Plane →L[ℝ] ℝ, IsSupporting μ r → SlopeCCW a r b →
        r ∈ supportSet μ p \ (supportSet μ p).extremePoints ℝ :=
  PartA.exists_corner_of_isGap_aux μ (extremeSlopes μ)
    (fun r hr => isSupporting_of_mem_extremeSlopes μ r hr)
    (fun q hq => extremePoints_supportSet_subset μ q hq) hab

end AhlbergHoffman.A2.Prescribed
