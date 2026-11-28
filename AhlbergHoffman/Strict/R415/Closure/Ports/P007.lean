/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.PhasedAnalysis
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts.GaugeLocality

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes Recipes.Access Improvement
/-- The phased spatial support lies in the box of radius `phasedRadius + 4` around the phase-zero registration, stated for the actual phased objects, with no input record assumed. -/
theorem phasedSpatialSupport_subset_box
    {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {p : ℝ} {μ : PlaneNorm} {S : Schedule μ}
    (_hPF : IsIIDWeights P F) (_hp : 1 < p)
    (_hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (_hμ : IsShapeNorm P μ)
    (I : Run P p S) (_hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (_hfine : 100*(1+‖I.plan.g.frame.toContinuousLinearMap‖) ≤ (I.n : ℝ)) (l : I.Λ) :
    phasedSpatialSupport I l ⊆ {i | Gauges.cell I (labelWorld l) ⟨0,I.plan.phaseSize.pos⟩ i ∈ Fields.square (phasedRadius I+4) (Gauges.registration I ⟨0,I.plan.phaseSize.pos⟩ l)} := by
  exact Proofs.PilotPorts.phasedSpatialSupport_subset_box I l

end AhlbergHoffman.Strict.R415.Closure
