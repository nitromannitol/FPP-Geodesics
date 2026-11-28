/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Dual
public import Mathlib.Analysis.Convex.Extreme

/-!
# The dual ball, its extreme points `E_*`, smooth and corner directions

Part II, Section 1.2; Part III, Section 5.1.

* `dualBall μ = {ρ : ρ ≤ μ}`; `extremeSlopes μ = E_*`, its extreme points;
* `IsSmoothDirection μ u`: `u` is a unit vector and `u / μ(u)` is a differentiability point
  (`I_{u/μ(u)}` is a singleton);
* `IsCornerDirection μ u`: `u` is a unit vector and `u / μ(u)` is a corner (`I_{u/μ(u)}` is
  nondegenerate).
-/

@[expose] public section

namespace AhlbergHoffman.A2

/-- The dual ball `{ρ ∈ (ℝ²)^* : ρ(x) ≤ μ(x) for all x}` (Part II, Section 1.2). -/
def dualBall (μ : PlaneNorm) : Set (Plane →L[ℝ] ℝ) :=
  {ρ | ∀ x : Plane, ρ x ≤ μ.1 x}

/-- `E_*` (Part III, Section 5.1): the extreme points of the dual ball. -/
def extremeSlopes (μ : PlaneNorm) : Set (Plane →L[ℝ] ℝ) :=
  (dualBall μ).extremePoints ℝ

/-- `u` is a smooth direction (Part II, Section 1.2): a unit vector with `u / μ(u)` a
differentiability point of `∂B`. -/
def IsSmoothDirection (μ : PlaneNorm) (u : Plane) : Prop :=
  ‖u‖ = 1 ∧ IsDiffPoint μ ((μ.1 u)⁻¹ • u)

/-- `u` is a corner direction (Part II, Section 1.2): a unit vector with `u / μ(u)` a
corner of `∂B`. -/
def IsCornerDirection (μ : PlaneNorm) (u : Plane) : Prop :=
  ‖u‖ = 1 ∧ IsCorner μ ((μ.1 u)⁻¹ • u)

end AhlbergHoffman.A2
