/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Ports.P026
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType

public import AhlbergHoffman.Strict.R415.Closure.Defs.PhasedAnalysis
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.GaugeIncrement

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

/-- Conditional form of `gauge_increment_mean`. This is the one finite-cell statement for both the
access estimates and the finite-cell comparison: fixed phases, neighbours in EVERY mesh, and the
gauge-minus-potential increment. -/
theorem gauge_increment_mean_obligation
    (hP026 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.phased_fixedPhaseComparison)
    : ∃ K : StructuralConstant μ,
    ∀ (S : Schedule μ) (I : Run P p S), (2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
      Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
      (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧ PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
        Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
      ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
      ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q) →
    ∀ (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (l l' : I.Λ),
      labelWorld l=labelWorld l' →
      (∀ a ω, |(phasedRegistration I a l (withPhases I π ω)).1-
        (phasedRegistration I a l' (withPhases I π ω)).1|+
        |(phasedRegistration I a l (withPhases I π ω)).2-
        (phasedRegistration I a l' (withPhases I π ω)).2| ≤ 1) →
      Integrable (fun ω => phasedGauge hPF hp hMoment hμ I l' (withPhases I π ω)-phasedGauge hPF hp hMoment hμ I l (withPhases I π ω)-
      (Gauges.potential hPF hp hMoment hμ I l' (withPhases I π ω)-Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω))) (I.Q F) ∧
      (∫ ω, |phasedGauge hPF hp hMoment hμ I l' (withPhases I π ω)-phasedGauge hPF hp hMoment hμ I l (withPhases I π ω)-
      (Gauges.potential hPF hp hMoment hμ I l' (withPhases I π ω)-Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω))| ∂I.Q F) ≤ K.at I*I.β := by
  refine ⟨fun _ H Cnet => (16 * ((8 * (H + 3) + 20 : ℕ) : ℝ) + 10) * (2 * Cnet), ?_⟩
  intro S I hside π l l' hw hnb
  exact Proofs.PilotAccess.gauge_increment_template hPF hp hMoment hμ I hside.2.2.2.1.2.2.1 π
    (fun a L L' hLL' z hz hd => hP026 hPF hp hMoment hμ S I hside a π L L' hLL' z hz hd) l l' hw hnb

/-- Discharge the listed closed source lemmas. -/
theorem gauge_increment_mean : ∃ K : StructuralConstant μ,
    ∀ (S : Schedule μ) (I : Run P p S), (2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
      Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
      (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧ PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
        Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
      ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
      ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q) →
    ∀ (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) (l l' : I.Λ),
      labelWorld l=labelWorld l' →
      (∀ a ω, |(phasedRegistration I a l (withPhases I π ω)).1-
        (phasedRegistration I a l' (withPhases I π ω)).1|+
        |(phasedRegistration I a l (withPhases I π ω)).2-
        (phasedRegistration I a l' (withPhases I π ω)).2| ≤ 1) →
      Integrable (fun ω => phasedGauge hPF hp hMoment hμ I l' (withPhases I π ω)-phasedGauge hPF hp hMoment hμ I l (withPhases I π ω)-
      (Gauges.potential hPF hp hMoment hμ I l' (withPhases I π ω)-Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω))) (I.Q F) ∧
      (∫ ω, |phasedGauge hPF hp hMoment hμ I l' (withPhases I π ω)-phasedGauge hPF hp hMoment hμ I l (withPhases I π ω)-
      (Gauges.potential hPF hp hMoment hμ I l' (withPhases I π ω)-Gauges.potential hPF hp hMoment hμ I l (withPhases I π ω))| ∂I.Q F) ≤ K.at I*I.β := by
  apply gauge_increment_mean_obligation (hP026 := @AhlbergHoffman.Strict.R415.Closure.phased_fixedPhaseComparison)

end AhlbergHoffman.Strict.R415.Closure
