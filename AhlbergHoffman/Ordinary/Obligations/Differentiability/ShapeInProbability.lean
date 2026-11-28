/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Infra.Shape.Moments
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Ordinary.Core.Crossing
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.ShapeInProbabilityAux

/-!
# The shape theorem in probability at deterministic roots

Source: Part I, Section 2 ((R): the shape theorem in probability at deterministic roots).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **The shape theorem in probability at deterministic roots** (Part I, Section 2, (R)). For i.i.d. weights and a shape
norm `μ`, for all `D, η > 0` the probability that some site `w` with `|w - A| ≤ D s` has
`|T(A, w) - μ(w - A)| > η s` tends to zero as `s → ∞`, uniformly in the root `A`. -/
theorem eventually_measure_exists_abs_passageTime_sub_gt_le (P : Measure Config) [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hP : IsIIDWeights P F) {μ : PlaneNorm} (hμ : IsShapeNorm P μ)
    (D η : ℝ) (hD : 0 < D) (hη : 0 < η) (δ : ℝ≥0∞) (hδ : 0 < δ) :
    ∃ s₀ : ℝ, ∀ s : ℝ, s₀ ≤ s → ∀ A : ℤ × ℤ,
      P {ω : Config | ∃ w : ℤ × ℤ, ‖toPlane (w - A)‖ ≤ D * s ∧
        η * s < |(passageTime ω A w : ℝ) - μ.1 (toPlane (w - A))|} ≤ δ := by
  obtain ⟨s₀, hs₀⟩ := ShapeInProbabilityAux.eventually_measure_originBad_le hμ hD hη hδ
  refine ⟨s₀, fun s hs A => ?_⟩
  have h := ShapeInProbabilityAux.measure_rootBad hP μ D η s A
  exact h.trans_le (hs₀ s hs)

end AhlbergHoffman.Ordinary
