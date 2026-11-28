/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import AhlbergHoffman.Statements.IsSupporting

/-!
# Supporting arcs, corners and differentiability points

Each `r ∈ 𝒮` is a *supporting functional*. For `p ∈ ∂B`, set `I_p := {r ∈ 𝒮 : r(p) = 1}`. A boundary
point `p ∈ ∂B` is a *differentiability point* if `I_p` is a singleton (its unique element is a *tangent
functional*), and a *corner* if `I_p = [r_p^-, r_p^+]` is a nondegenerate closed arc of `𝒮`. Here `𝒮` is
`{r | IsSupporting μ r}`, with `IsSupporting` from the A1 development. The relative interior `int I_p` is
`I_p` minus its extreme points, as in the gap structure of the slope set (`slopeSet_supports_and_gaps`).
-/

@[expose] public section

namespace AhlbergHoffman.A2

/-- `I_p`: the supporting functionals `r ∈ 𝒮` with `r(p) = 1`. -/
def supportSet (μ : PlaneNorm) (p : Plane) : Set (Plane →L[ℝ] ℝ) :=
  {r | IsSupporting μ r ∧ r p = 1}

/-- `int I_p`: the points of `I_p` that are not its endpoints (extreme points). -/
def supportInterior (μ : PlaneNorm) (p : Plane) : Set (Plane →L[ℝ] ℝ) :=
  supportSet μ p \ (supportSet μ p).extremePoints ℝ

/-- `p ∈ ∂B` is a *corner*: `I_p` has more than one point. -/
def IsCorner (μ : PlaneNorm) (p : Plane) : Prop :=
  μ.1 p = 1 ∧ (supportSet μ p).Nontrivial

/-- `p ∈ ∂B` is a *differentiability point*: `I_p` is a singleton. -/
def IsDiffPoint (μ : PlaneNorm) (p : Plane) : Prop :=
  μ.1 p = 1 ∧ ∃ r : Plane →L[ℝ] ℝ, supportSet μ p = {r}

theorem mem_supportSet {μ : PlaneNorm} {p : Plane} {r : Plane →L[ℝ] ℝ} :
    r ∈ supportSet μ p ↔ IsSupporting μ r ∧ r p = 1 :=
  Iff.rfl

end AhlbergHoffman.A2
