/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Ports.P008
public import AhlbergHoffman.Strict.R415.Closure.Ports.P015
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType

public import AhlbergHoffman.Strict.R415.Closure.Defs.PhasedAnalysis
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts.FixedPhaseComparison

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes Recipes.Access Improvement
variable {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  {p : ℝ} {μ : PlaneNorm}
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
include hPF hp hMoment hμ

/-- Fixed-PHASE adapter, not the phase-averaged `LocalComparison` input.
Version of `LocalComparison.exists_fixedPhaseComparison` (FixedComparison.lean)
and `integral_comparisonEnvelope_le` (ComparisonEnvelopes.lean).
Radius H+2 and error 2*Cnet*beta. -/
theorem phased_fixedPhaseComparison_obligation
    (_hP008 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.phasedGauge_withPhases_dependsOn_box)
    (_hP015 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.phasedRegistration_nearest)
    (S : Schedule μ) (I : Run P p S)
    (hside : (2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
      Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
      (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧ PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
        Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
      ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
      ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q)) (a : Fin (I.plan.phaseSize : ℕ))
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (l l' : I.Λ)
    (hw : labelWorld l=labelWorld l') (z : ℤ × ℤ)
    (hz : ∀ ω, phasedRegistration I a l (withPhases I π ω)=z)
    (hd : ∀ ω, |(phasedRegistration I a l (withPhases I π ω)).1-
      (phasedRegistration I a l' (withPhases I π ω)).1|+
      |(phasedRegistration I a l (withPhases I π ω)).2-
      (phasedRegistration I a l' (withPhases I π ω)).2| ≤ 1) :
    ∃ e : I.Ω → ℝ,
      Measurable[World.observation {i | Gauges.cell I (labelWorld l) a i ∈ Fields.square (I.plan.H+2) z}] e ∧
      Integrable e (I.Q F) ∧
      (∫ ω, |e ω-(Gauges.potential hPF hp hMoment hμ I l' (withPhases I π ω)-
        Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω))| ∂I.Q F) ≤ 2*I.plan.Cnet*I.β := by
  exact Proofs.PilotPorts.phased_fixedPhaseComparison hPF hp hMoment hμ I
    ⟨⟨hside.2.2.2.1.1, hside.2.2.2.1.2.1⟩, hside.2.2.2.1.2.2.1, hside.2.2.2.1.2.2.2⟩ a π l l' hw z
    hz hd

/-- Discharge the listed closed source lemmas. -/
theorem phased_fixedPhaseComparison (S : Schedule μ) (I : Run P p S)
    (hside : (2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
      Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
      (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧ PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
        Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
      ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
      ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q)) (a : Fin (I.plan.phaseSize : ℕ))
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (l l' : I.Λ)
    (hw : labelWorld l=labelWorld l') (z : ℤ × ℤ)
    (hz : ∀ ω, phasedRegistration I a l (withPhases I π ω)=z)
    (hd : ∀ ω, |(phasedRegistration I a l (withPhases I π ω)).1-
      (phasedRegistration I a l' (withPhases I π ω)).1|+
      |(phasedRegistration I a l (withPhases I π ω)).2-
      (phasedRegistration I a l' (withPhases I π ω)).2| ≤ 1) :
    ∃ e : I.Ω → ℝ,
      Measurable[World.observation {i | Gauges.cell I (labelWorld l) a i ∈ Fields.square (I.plan.H+2) z}] e ∧
      Integrable e (I.Q F) ∧
      (∫ ω, |e ω-(Gauges.potential hPF hp hMoment hμ I l' (withPhases I π ω)-
        Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω))| ∂I.Q F) ≤ 2*I.plan.Cnet*I.β := by
  apply phased_fixedPhaseComparison_obligation (hPF := hPF) (hp := hp) (hMoment := hMoment) (hμ := hμ) (_hP008 := @AhlbergHoffman.Strict.R415.Closure.phasedGauge_withPhases_dependsOn_box) (_hP015 := @AhlbergHoffman.Strict.R415.Closure.phasedRegistration_nearest)
  all_goals assumption

end AhlbergHoffman.Strict.R415.Closure
