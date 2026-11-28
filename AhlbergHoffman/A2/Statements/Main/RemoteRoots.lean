/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.ShapeHypotheses
public import AhlbergHoffman.A2.Shape.Spine

/-!
# Remote roots

Almost surely, for every `η > 0` there exists `N₀(ω, η) < ∞` such that whenever `|x| ≥ N₀(ω, η)`,
`|T(x, x + z) - μ(z)| ≤ η max(|x|, |z|)` for all `z ∈ ℤ²`. The proofs are in
`AhlbergHoffman.A2.Shape.Spine`.

Reading: `|·|` is the Euclidean norm; `μ(z)` is the time constant of `z ∈ ℤ²`, the value at `z` of
the shape norm (`exists_isShapeNorm_eq_timeConstant`). Minimal hypotheses: `ShapeHypotheses`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

/-- **Remote roots**: almost surely, for every `η > 0` there is `N₀` with
`|T(x, x + z) - μ(z)| ≤ η max(|x|, |z|)` whenever `|x| ≥ N₀`, for all `z`. -/
theorem ae_remote_roots (P : Measure Config) [IsProbabilityMeasure P] (hP : ShapeHypotheses P) :
    ∀ᵐ ω ∂P, ∀ η : ℝ, 0 < η → ∃ N₀ : ℝ, ∀ x : ℤ × ℤ, N₀ ≤ ‖toPlane x‖ → ∀ z : ℤ × ℤ,
      |(passageTime ω x (x + z) : ℝ) - timeConstant P z| ≤ η * max ‖toPlane x‖ ‖toPlane z‖ :=
  by exact Spine.ae_remote_roots P hP

/-- **Remote roots under A2.** -/
theorem ae_remote_roots_of_assumptionA2 (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    ∀ᵐ ω ∂P, ∀ η : ℝ, 0 < η → ∃ N₀ : ℝ, ∀ x : ℤ × ℤ, N₀ ≤ ‖toPlane x‖ → ∀ z : ℤ × ℤ,
      |(passageTime ω x (x + z) : ℝ) - timeConstant P z| ≤ η * max ‖toPlane x‖ ‖toPlane z‖ :=
  by exact ae_remote_roots P hP.toShapeHypotheses

end AhlbergHoffman.A2
