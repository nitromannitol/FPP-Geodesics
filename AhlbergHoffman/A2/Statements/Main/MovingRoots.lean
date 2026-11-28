/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.ShapeHypotheses
public import AhlbergHoffman.A2.Shape.Spine

/-!
# Moving roots

On one almost sure event, `sup_{x, y ∈ K_{Rn}} |T(x, y) - μ(y - x)| = o(n)` as `n → ∞`, for every
`R < ∞`. The proofs are in `AhlbergHoffman.A2.Shape.Spine`.

Reading: `K_{Rn} = [-Rn, Rn]² ∩ ℤ²`; "`sup … = o(n)`" is written without a supremum as
"for every `η > 0`, eventually in `n`, every `x, y ∈ K_{Rn}` satisfy `|T(x, y) - μ(y - x)| ≤ η n`";
`μ(y - x)` is the time constant of `y - x ∈ ℤ²`, the value at `y - x` of the shape norm
(`exists_isShapeNorm_eq_timeConstant`). The quantifiers over `R` and `η` are inside the almost sure
event. Minimal hypotheses: `ShapeHypotheses`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

/-- **Moving roots**: almost surely, for every `R` and every `η > 0`, for all large `n`,
`|T(x, y) - μ(y - x)| ≤ η n` for all `x, y ∈ [-Rn, Rn]²`. -/
theorem ae_moving_roots (P : Measure Config) [IsProbabilityMeasure P] (hP : ShapeHypotheses P) :
    ∀ᵐ ω ∂P, ∀ R η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ x y : ℤ × ℤ,
      (|(x.1 : ℝ)| ≤ R * n ∧ |(x.2 : ℝ)| ≤ R * n) → (|(y.1 : ℝ)| ≤ R * n ∧ |(y.2 : ℝ)| ≤ R * n) →
        |(passageTime ω x y : ℝ) - timeConstant P (y - x)| ≤ η * n :=
  by exact Spine.ae_moving_roots P hP

/-- **Moving roots under A2.** -/
theorem ae_moving_roots_of_assumptionA2 (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    ∀ᵐ ω ∂P, ∀ R η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ x y : ℤ × ℤ,
      (|(x.1 : ℝ)| ≤ R * n ∧ |(x.2 : ℝ)| ≤ R * n) → (|(y.1 : ℝ)| ≤ R * n ∧ |(y.2 : ℝ)| ≤ R * n) →
        |(passageTime ω x y : ℝ) - timeConstant P (y - x)| ≤ η * n :=
  by exact ae_moving_roots P hP.toShapeHypotheses

end AhlbergHoffman.A2
