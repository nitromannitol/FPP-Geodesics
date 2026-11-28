/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.ShapeHypotheses
public import AhlbergHoffman.A2.Shape.SpineErgodic

/-!
# The square-average ergodic theorem

The multiparameter ergodic theorem for averages over the boxes of `ℤ²`, for the full group of
translations. The proofs are in `AhlbergHoffman.A2.Shape.SpineErgodic`.

* `ae_tendsto_squareAverage_of_commute`: for two commuting measure-preserving measurable
  equivalences of a probability space whose jointly invariant sets are trivial, and `f ∈ L^r` with
  `r > 1` (`r = ∞` allowed), the averages of `f (T₁^i (T₂^j x))` over `|i|, |j| ≤ N` converge
  almost everywhere to `∫ f`; no single map is assumed ergodic;
* `ae_tendsto_latticeSquareAverage` (minimal hypothesis: full-group ergodicity): the averages of
  `F ∘ θ_z` over `z ∈ [-N, N]²` converge almost surely to `E F`;
* `ae_tendsto_latticeSquareAverage_of_assumptionA2`: the same under A2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

/-- **The square-average ergodic theorem, generic form**: square averages for two commuting, jointly
ergodic, measure-preserving equivalences and `f ∈ L^r`, `r > 1`. -/
theorem ae_tendsto_squareAverage_of_commute {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {T₁ T₂ : α ≃ᵐ α} (h₁ : MeasurePreserving T₁ μ μ)
    (h₂ : MeasurePreserving T₂ μ μ) (hcomm : ∀ x, T₁ (T₂ x) = T₂ (T₁ x))
    (herg : ∀ s : Set α, MeasurableSet s → T₁ ⁻¹' s = s → T₂ ⁻¹' s = s → μ s = 0 ∨ μ s = 1)
    {r : ℝ≥0∞} (hr : 1 < r) {f : α → ℝ} (hf : MemLp f r μ) :
    ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => (∑ i ∈ Finset.Icc (-(N : ℤ)) N, ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
      f ((T₁.toEquiv ^ i) ((T₂.toEquiv ^ j) x))) / (2 * N + 1) ^ 2) atTop
      (𝓝 (∫ y, f y ∂μ)) :=
  by exact Spine.ae_tendsto_squareAverage_of_commute h₁ h₂ hcomm herg hr hf

/-- **The square-average ergodic theorem on the lattice**: under full-group ergodicity, the averages
of `F ∈ L^r`, `r > 1`, over the shifts `θ_z`, `z ∈ [-N, N]²`, converge almost surely to `E F`. -/
theorem ae_tendsto_latticeSquareAverage (P : Measure Config) [IsProbabilityMeasure P]
    (hP : IsTranslationErgodic P) {r : ℝ≥0∞} (hr : 1 < r) {F : Config → ℝ} (hF : MemLp F r P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ => (∑ i ∈ Finset.Icc (-(N : ℤ)) N, ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
      F (latticeShift (i, j) ω)) / (2 * N + 1) ^ 2) atTop (𝓝 (∫ ω, F ω ∂P)) :=
  by exact Spine.ae_tendsto_latticeSquareAverage P hP hr hF

/-- **The square-average ergodic theorem under A2.** -/
theorem ae_tendsto_latticeSquareAverage_of_assumptionA2 (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P) {r : ℝ≥0∞} (hr : 1 < r) {F : Config → ℝ}
    (hF : MemLp F r P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ => (∑ i ∈ Finset.Icc (-(N : ℤ)) N, ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
      F (latticeShift (i, j) ω)) / (2 * N + 1) ^ 2) atTop (𝓝 (∫ ω, F ω ∂P)) :=
  by exact ae_tendsto_latticeSquareAverage P hP.ergodic hr hF

end AhlbergHoffman.A2
