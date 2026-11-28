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
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.CornerEndpointsAux

/-!
# A corner has exactly two endpoints
Part III, Section 4.3 ("I = I_{u/μ(u)} ... each endpoint of I"), Part III, Theorem 4.1 (thm:exclusion: the two endpoints of I_{u/μ(u)}); Part II, Section 1.2 (corner).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **A corner has exactly two endpoints** (Part III, Section 4.3). If the supporting segment
`I_p = {r : r p = 1}` at a boundary point `p` has more than one point, it has exactly two extreme points `r₁ ≠ r₂`. -/
theorem exists_two_extremePoints_supportSet (μ : PlaneNorm) (p : Plane) (hp : μ.1 p = 1)
    (hnt : (supportSet μ p).Nontrivial) :
    ∃ r₁ r₂ : Plane →L[ℝ] ℝ, r₁ ≠ r₂ ∧ (supportSet μ p).extremePoints ℝ = {r₁, r₂} := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp
  obtain ⟨q, hq⟩ := cornerEndpoints_exists_pair hp0
  refine cornerEndpoints_extremePoints_of_injOn (AhlbergHoffman.A2.PartA.isCompact_supportSet μ p)
    (cornerEndpoints_convex_supportSet hp) hnt (ContinuousLinearMap.apply ℝ ℝ q) ?_
  intro r hr s hs h
  exact hq r s (hr.2.trans hs.2.symm) h

end AhlbergHoffman.A2.Prescribed
