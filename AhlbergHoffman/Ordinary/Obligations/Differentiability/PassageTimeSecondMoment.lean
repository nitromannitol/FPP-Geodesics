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
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.PassageTimeSecondMomentAuxGeometry

/-!
# Second moment of the largest passage time along a column segment

Source: Part I, Sections 2 and 3 (the L^2 norm of a sum of least detour costs; domination on the event J = l).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Second moment of the largest passage time along a column segment** (Part I, Sections 2 and 3). For i.i.d. weights, a
root `A` and the sites `(c, y)`, `y₁ ≤ y ≤ y₂`, the second moment of `max_y T(A, (c, y))` is at most `N²` times
`9^6 E min(t₁, …, t₄)²`, where `N = |c - A₁| + |y₁ - A₂| + (y₂ - y₁)` is the length of the connecting path. -/
theorem lintegral_sq_iSup_passageTime_le (P : Measure Config) [IsProbabilityMeasure P] {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) (A : ℤ × ℤ) (c y₁ y₂ : ℤ) :
    ∫⁻ ω, (⨆ y ∈ Finset.Icc y₁ y₂, (passageTime ω A (c, y) : ℝ≥0∞)) ^ 2 ∂P ≤
      9 ^ 6 * (∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P) *
        (((c - A.1).natAbs + (y₁ - A.2).natAbs + (y₂ - y₁).toNat : ℕ) : ℝ≥0∞) ^ 2 := by
  open PassageTimeSecondMomentAux in
  calc ∫⁻ ω, (⨆ y ∈ Finset.Icc y₁ y₂, (passageTime ω A (c, y) : ℝ≥0∞)) ^ 2 ∂P
      ≤ ∫⁻ ω, (((∑ i ∈ idxSet A c y₁ y₂, cost A c y₁ i ω : ℝ≥0)) : ℝ≥0∞) ^ 2 ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        gcongr
        refine iSup₂_le fun y hy ↦ ?_
        exact_mod_cast passageTime_le_sum_cost ω A c y₁ y₂ y hy
    _ ≤ ((idxSet A c y₁ y₂).card : ℝ≥0∞) ^ 2 * (9 ^ 6 * ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P) := by
        refine lintegral_sq_sum_le _ _ (measurable_cost A c y₁) _ fun i _ ↦ ?_
        rcases i with k | k | k
        · exact Shape.lintegral_sq_hCost hP _
        · exact Shape.lintegral_sq_vCost hP _
        · exact Shape.lintegral_sq_vCost hP _
    _ = _ := by
        rw [card_idxSet]
        ring

end AhlbergHoffman.Ordinary
