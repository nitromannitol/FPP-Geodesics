/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Shape.Basic
public import AhlbergHoffman.A2.Shape.NormAux
public import AhlbergHoffman.A2.Shape.SymmetryAux

/-!
# The norm and its symmetries

Subadditivity and stationarity give `μ(q₁ + q₂) ≤ μ(q₁) + μ(q₂)`, `μ(kq) = kμ(q)`
(`k ≥ 0`), and `μ(q) ≤ ‖q‖₁ E[ω_e]`. Extending `μ` to `ℚ²` by positive homogeneity and to `ℝ²` by
Lipschitz continuity yields a lattice-symmetric seminorm `μ`. By A2 (iii), `μ` is a norm.

* Under translation invariance, A2 (ii) and A2 (iii) the time constant is the restriction to
  `ℤ²` of a norm (for instance through `exists_ptNorm_extend` of FPP-variance, as in
  `Infra/Shape/Norm.lean`, with the lower bound given by (iii)).
* Under the quarter turn (resp. the reflection) invariance of `P`, every shape norm is
  invariant under the same map of the plane (the limit shape `B` necessarily has all the symmetries
  of `ℤ²`). One route: `T_{ρ·ω}(0, z) = T_ω(0, ρz)`, so
  `|μ(ρ z) - μ(z)| = o(|z|)`, hence `μ ∘ ρ = μ` on `ℤ²` by homogeneity and on `ℝ²` by continuity;
  or `μ ∘ ρ` is again a shape norm and `isShapeNorm_unique` applies.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

variable {P : Measure Config}

/-- **The time constant is a norm**: the restriction to `ℤ²` of a norm on the
plane. -/
theorem exists_planeNorm_eq_timeConstant [IsProbabilityMeasure P]
    (hinv : IsTranslationInvariant P) (hm : HasMomentTwoPlus P) (hb : IsShapeBounded P) :
    ∃ μ : PlaneNorm, ∀ z : ℤ × ℤ, μ.1 (toPlane z) = timeConstant P z :=
  exists_planeNorm_eq_timeConstant' hinv hm hb

/-- **Quarter-turn symmetry of the shape norm.** -/
theorem isShapeNorm_planeRot [IsProbabilityMeasure P] (hrot : MeasurePreserving rotateConfig P P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) (x : Plane) : μ.1 (planeRot x) = μ.1 x :=
  isShapeNorm_planeRot' hrot hμ x

/-- **Reflection symmetry of the shape norm.** -/
theorem isShapeNorm_planeRefl [IsProbabilityMeasure P]
    (hrefl : MeasurePreserving reflectConfig P P) {μ : PlaneNorm} (hμ : IsShapeNorm P μ)
    (x : Plane) : μ.1 (planeRefl x) = μ.1 x :=
  isShapeNorm_planeRefl' hrefl hμ x

end AhlbergHoffman.A2
