/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Shape.Bypass
public import AhlbergHoffman.Infra.Ergodic.IIDPermutation

/-!
# The product law of the weights

For a probability measure `F` on `[0, ∞)`, the product measure `Measure.infinitePi fun _ ↦ F` on
the configurations is a law under which the weights are independent with common law `F`
(`isIIDWeights_infinitePi`), and it is the only one (`eq_infinitePi_of_isIIDWeights`).

Under such a law the four weights at the origin are independent with law `F`, so the second moment
of their minimum is the integral of the squared minimum against `Measure.pi fun _ : Fin 4 ↦ F`
(`lintegral_sq_minEdge`). Hence assumption A1 for the product law is a condition on `F` alone:
`F` has no atoms and the minimum of four independent copies of `F` has a finite second moment
(`assumptionA1_infinitePi`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Release

/-- Under the product law the weights are independent, each with law `F`. -/
theorem isIIDWeights_infinitePi (F : Measure ℝ≥0) [IsProbabilityMeasure F] :
    IsIIDWeights (Measure.infinitePi fun _ : Edge ↦ F) F :=
  ⟨iIndepFun_infinitePi (P := fun _ : Edge ↦ F) (X := fun _ ↦ id) (fun _ ↦ measurable_id),
    fun e ↦ (measurePreserving_eval_infinitePi (fun _ : Edge ↦ F) e).hasLaw⟩

/-- A law under which the weights are independent with common law `F` is the product law. -/
theorem eq_infinitePi_of_isIIDWeights {P : Measure Config} {F : Measure ℝ≥0}
    (hP : IsIIDWeights P F) : P = Measure.infinitePi fun _ : Edge ↦ F := by
  have := hP.1.isProbabilityMeasure
  have : IsProbabilityMeasure F := by
    rw [← (hP.2 (hEdge 0)).map_eq]
    exact (Measure.isProbabilityMeasure_map_iff (hP.2 _).aemeasurable).2 inferInstance
  exact eq_infinitePi_of_iIndepFun hP.1 hP.2

/-- The four weights at the origin are independent with law `F`. -/
theorem map_originEdges {P : Measure Config} {F : Measure ℝ≥0} [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) :
    P.map (fun ω (i : Fin 4) ↦ ω (Shape.originEdges i)) = Measure.pi fun _ : Fin 4 ↦ F := by
  have hind : iIndepFun (fun (i : Fin 4) (ω : Config) ↦ ω (Shape.originEdges i)) P :=
    hP.1.precomp Shape.originEdges_injective
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (measurable_pi_apply _).aemeasurable).1 hind]
  congr 1
  funext i
  exact (hP.2 _).map_eq

/-- The second moment of the minimum of the four weights at the origin, as an integral against
the law of four independent copies of `F`. -/
theorem lintegral_sq_minEdge {P : Measure Config} {F : Measure ℝ≥0} [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) :
    ∫⁻ ω, (Shape.minEdge ω : ℝ≥0∞) ^ 2 ∂P =
      ∫⁻ t, ((min (min (t 0) (t 1)) (min (t 2) (t 3)) : ℝ≥0) : ℝ≥0∞) ^ 2
        ∂(Measure.pi fun _ : Fin 4 ↦ F) := by
  rw [← map_originEdges hP, lintegral_map (by fun_prop)
    (Measurable.of_eval fun i ↦ measurable_pi_apply _)]
  rfl

/-- **Assumption A1 for the product law.** If `F` has no atoms and the minimum of four
independent copies of `F` has a finite second moment, the product law satisfies A1. -/
theorem assumptionA1_infinitePi (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : ∀ x : ℝ≥0, F {x} = 0)
    (hmom : ∫⁻ t, ((min (min (t 0) (t 1)) (min (t 2) (t 3)) : ℝ≥0) : ℝ≥0∞) ^ 2
      ∂(Measure.pi fun _ : Fin 4 ↦ F) < ∞) :
    AssumptionA1 (Measure.infinitePi fun _ : Edge ↦ F) :=
  ⟨F, inferInstance, isIIDWeights_infinitePi F, hF,
    (lintegral_sq_minEdge (isIIDWeights_infinitePi F)).trans_lt hmom⟩

end AhlbergHoffman.Release
