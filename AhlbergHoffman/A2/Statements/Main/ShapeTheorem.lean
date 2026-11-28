/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.ShapeHypotheses
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.A2.Shape.Spine

/-!
# The shape theorem under A2

Almost surely `limsup_{|z|→∞} |T(0, z) - μ(z)| / |z| = 0`, where the time constant `μ`, extended to
`ℝ²`, is a norm with all the symmetries of `ℤ²`. The proofs are in `AhlbergHoffman.A2.Shape.Spine`.

* `exists_isShapeNorm_eq_timeConstant` (minimal hypotheses `ShapeHypotheses`): a norm `μ` with the
  property `IsShapeNorm P μ` of the A1 statements, equal on `ℤ²` to the time constant;
* `isShapeNorm_symmetric` (minimal hypothesis A2 (i)): every shape norm is invariant under the
  quarter turn and the reflection of the plane (by `isShapeNorm_unique` there is at most one shape
  norm);
* `exists_isShapeNorm_of_assumptionA2`: the three properties together under A2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

/-- **The shape theorem**: under the shape hypotheses there is a norm `μ` on the plane with
`T(0, z) = μ(z) + o(|z|)` almost surely, equal on `ℤ²` to the time constant. -/
theorem exists_isShapeNorm_eq_timeConstant (P : Measure Config) [IsProbabilityMeasure P]
    (hP : ShapeHypotheses P) :
    ∃ μ : PlaneNorm, IsShapeNorm P μ ∧ ∀ z : ℤ × ℤ, μ.1 (toPlane z) = timeConstant P z :=
  by exact Spine.exists_isShapeNorm_eq_timeConstant P hP

/-- **Symmetries of the shape norm**: under A2 (i), every shape norm is invariant under the quarter
turn and the reflection of the plane. -/
theorem isShapeNorm_symmetric (P : Measure Config) [IsProbabilityMeasure P]
    (hP : IsLatticeSymmetric P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) :
    ∀ x : Plane, μ.1 (planeRot x) = μ.1 x ∧ μ.1 (planeRefl x) = μ.1 x :=
  by exact Spine.isShapeNorm_symmetric P hP hμ

/-- **The shape theorem under A2**: the shape norm exists, equals the time constant on `ℤ²` and has
the symmetries of `ℤ²`. -/
theorem exists_isShapeNorm_of_assumptionA2 (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    ∃ μ : PlaneNorm, IsShapeNorm P μ ∧ (∀ z : ℤ × ℤ, μ.1 (toPlane z) = timeConstant P z) ∧
      ∀ x : Plane, μ.1 (planeRot x) = μ.1 x ∧ μ.1 (planeRefl x) = μ.1 x :=
  by
    obtain ⟨μ, hμ, hagree⟩ := exists_isShapeNorm_eq_timeConstant P hP.toShapeHypotheses
    exact ⟨μ, hμ, hagree, isShapeNorm_symmetric P hP.symmetric hμ⟩

end AhlbergHoffman.A2
