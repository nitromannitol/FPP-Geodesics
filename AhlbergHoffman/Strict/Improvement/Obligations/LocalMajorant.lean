/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import AhlbergHoffman.Strict.Improvement.Core.Conditioning
public import AhlbergHoffman.Strict.Improvement.Obligations.MergeWorldMeasurePreserving
public import AhlbergHoffman.Strict.Improvement.Obligations.LocalMajorantAux

/-!
# A local measurable majorant with the same mean

Source: Part V, Section 4.3 ("It is local because the road windows and their gauges are local. A supremum of a signed same-road cost
on a closed occurrence window is measurable …"; "Its expectation is `O(β)`, regardless of how many microscopic occurrences
lie in the windows"; locality of the variable `V`). Generic. Let `(z i)_{i ∈ ι}` be a family of nonnegative quantities,
almost surely unchanged when the inputs outside a region `R` are resampled (simultaneously for all `i`), and let `A` be a measurable
majorant almost surely: `z i x ≤ A x` for all `i`. Then the conditional mean `V x = ∫⁻ A (mergeWorld R x y) dy` of `A` given the inputs in `R`
is measurable, exactly `R`-local, has the same lower integral as `A`, and almost surely majorizes every `z i`. Proof:
`mergeWorld R (mergeWorld R x y) y' = mergeWorld R x y'`; for almost every `(x, y)`, `z i x = z i (mergeWorld R x y) ≤ A (mergeWorld R x y)`
(`mergeWorld_measurePreserving`), so `z i x ≤ ∫⁻ A (mergeWorld R x y) dy`; Tonelli with `mergeWorld_measurePreserving` gives measurability and `∫⁻ V = ∫⁻ A`.
The indices `i` of a family are arbitrary, so no supremum over an uncountable set has to be shown measurable. The proofs of
`costBounds` and `gaugeTail` use its variant `localMajorant_of_le` (`GaugeTailAuxLocal`); the proofs of the main
theorems do not import this module.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The conditional mean of a measurable majorant is a local measurable majorant with the same mean (Part V, Section 4.3). -/
theorem localMajorant
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (U : PrivateField) {Λ : Type} (R : Set Plane) {ι : Type}
    (A : World U Λ → ℝ≥0∞) (hA : letI := worldMeasurableSpace U Λ; Measurable A)
    (z : ι → World U Λ → ℝ≥0∞)
    (hloc : letI := worldMeasurableSpace U Λ
      ∀ᵐ x ∂(worldLaw P U Λ), ∀ᵐ y ∂(worldLaw P U Λ), ∀ i, z i (mergeWorld R x y) = z i x)
    (hle : letI := worldMeasurableSpace U Λ
      ∀ᵐ x ∂(worldLaw P U Λ), ∀ i, z i x ≤ A x) :
    letI := worldMeasurableSpace U Λ
    ∃ V : World U Λ → ℝ≥0∞, Measurable V ∧ (∀ x y, V (mergeWorld R x y) = V x) ∧
      ∫⁻ x, V x ∂(worldLaw P U Λ) = ∫⁻ x, A x ∂(worldLaw P U Λ) ∧
      ∀ᵐ x ∂(worldLaw P U Λ), ∀ i, z i x ≤ V x := by
  let := worldMeasurableSpace U Λ
  have hprob : IsProbabilityMeasure (worldLaw P U Λ) := by
    let := U.sampleMeasurable
    let : ∀ i, IsProbabilityMeasure (U.law i) := U.probability
    unfold worldLaw
    infer_instance
  have hmp := mergeWorld_measurePreserving P F hPF U (Λ := Λ) R
  have hmeas : Measurable (fun w : World U Λ × World U Λ => mergeWorld R w.1 w.2) := hmp.measurable
  refine ⟨fun x => ∫⁻ y, A (mergeWorld R x y) ∂(worldLaw P U Λ), ?_, ?_, ?_, ?_⟩
  · exact (hA.comp hmeas).lintegral_prod_right'
  · intro x y
    simp only [mergeWorld_mergeWorld_right]
  · calc ∫⁻ x, (∫⁻ y, A (mergeWorld R x y) ∂(worldLaw P U Λ)) ∂(worldLaw P U Λ)
        = ∫⁻ w, A (mergeWorld R w.1 w.2) ∂((worldLaw P U Λ).prod (worldLaw P U Λ)) :=
          (lintegral_prod (fun w => A (mergeWorld R w.1 w.2)) (hA.comp hmeas).aemeasurable).symm
      _ = ∫⁻ x, A x ∂(worldLaw P U Λ) := hmp.lintegral_comp hA
  · have h1 : ∀ᵐ w ∂((worldLaw P U Λ).prod (worldLaw P U Λ)),
        ∀ i, z i (mergeWorld R w.1 w.2) ≤ A (mergeWorld R w.1 w.2) :=
      hmp.quasiMeasurePreserving.ae hle
    have h2 := Measure.ae_ae_of_ae_prod h1
    filter_upwards [hloc, h2] with x hx1 hx2 i
    calc z i x = ∫⁻ _y, z i x ∂(worldLaw P U Λ) := by simp
      _ ≤ ∫⁻ y, A (mergeWorld R x y) ∂(worldLaw P U Λ) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hx1, hx2] with y hy1 hy2
        rw [← hy1 i]
        exact hy2 i

end AhlbergHoffman.Strict.Improvement
