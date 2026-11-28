/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Assembly.Steps

/-! # The contraction property

This file proves `contraction_property_closure`: for i.i.d. weights with a finite `p`-th moment,
`p > 1`, and an atom of mass less than `1/2` at the essential infimum, the contraction property
holds for every shape norm. The proof introduces no extra hypothesis.
-/

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator

/-- **The contraction property**, through the one ordered construction. -/
theorem contraction_property_closure
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ContractionProperty P μ := by
  have hn : OrderedNumeric hPF hp hMoment hμ (orderedData hPF hp hMoment hμ) :=
    ordered_numeric hPF hp hMoment hμ hAtom
  have hb := initial_uniform hPF hp hMoment hμ
  have h2b := link_moments_uniform hPF hp hMoment hAtom hμ hn
  have h3b := access_tail_uniform hPF hp hMoment hAtom hμ hn
  have h4b := extraction_uniform hPF hp hMoment hAtom hμ hn
  obtain ⟨t, ht⟩ := (hb.and (h2b.and (h3b.and h4b))).exists_threshold
  have hi := fun I => (ht I).1
  have h1 : H1 (construction hPF hp hMoment hμ t) := ⟨hn.1, hn.2.1⟩
  have h2 : H2 (F := F) (construction hPF hp hMoment hμ t) := fun I => (ht I).2.1
  have h3 : H3 (F := F) (construction hPF hp hMoment hμ t) := fun I => (ht I).2.2.1
  have h4 : H4 (F := F) (construction hPF hp hMoment hμ t) := fun I => (ht I).2.2.2
  exact Integrator.contraction_property_of_parts P F hPF p hp hMoment hAtom μ hμ
    (construction hPF hp hMoment hμ t) h1 h2 h3 h4
    (primary_estimates_assembly hPF hp hMoment hAtom hμ hn t hi h1 h2 h3 h4)
    (replacement_assembly hPF hp hMoment hAtom hμ hn t hi)
    (world_roads_assembly hPF hp hMoment hAtom hμ hn t hi)
    (accounting_assembly hPF hp hMoment hAtom hμ hn t hi)

end AhlbergHoffman.Strict.R415.Closure
