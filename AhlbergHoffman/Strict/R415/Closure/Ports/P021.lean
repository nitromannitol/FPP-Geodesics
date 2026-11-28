/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Ports.P003
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType

public import AhlbergHoffman.Strict.R415.Closure.Defs.PhasedAnalysis

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes Recipes.Access Improvement
variable {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  {p : ℝ} {μ : PlaneNorm} {S : Schedule μ}
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
include hPF hp hMoment hμ

/-- Integrability of the phased negative envelope, stated for the actual phased objects, with no input record assumed. -/
theorem integrable_phasedNegativeEnvelope_obligation
    (hP003 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.integrable_phasedGauge)
    (I : Run P p S) (w : WorldKey) :
    Integrable (phasedNegativeEnvelope hPF hp hMoment hμ I w) (I.Q F) := by
  have hE : ∀ z, Integrable (fun ω => phasedMarkedError hPF hp hMoment hμ I w z ω) (I.Q F) :=
    fun z => (hP003 hPF hp hMoment hμ I _).sub
      (Recipes.Integrator.integrable_potential hPF hp hMoment hμ I _)
  exact ((Recipes.Integrator.LinkCoding.MomentEstimates.integrable_anchorErrorEnvelope I _
      hE).const_mul 2).add
    (((Recipes.Integrator.LinkCoding.MomentEstimates.integrable_wallDefectEnvelope hPF hp hMoment
      hμ I w 0 (-2) 1).add
      (Recipes.Integrator.LinkCoding.MomentEstimates.integrable_wallDefectEnvelope hPF hp hMoment
        hμ I w 1 (-2) 1)).const_mul 3)

/-- Discharge the listed closed source lemmas. -/
theorem integrable_phasedNegativeEnvelope (I : Run P p S) (w : WorldKey) :
    Integrable (phasedNegativeEnvelope hPF hp hMoment hμ I w) (I.Q F) := by
  apply integrable_phasedNegativeEnvelope_obligation (hPF := hPF) (hp := hp) (hMoment := hMoment) (hμ := hμ) (hP003 := @AhlbergHoffman.Strict.R415.Closure.integrable_phasedGauge)

end AhlbergHoffman.Strict.R415.Closure
