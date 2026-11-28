/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O006
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPorts.PhaseAverage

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

/-- Phase averaging of `gauge_increment_mean` to the finite-cell comparison;
finite-phase disintegration and Fubini, no second finite-cell claim. -/
theorem phase_average_gauge_comparison
    (hfixed : closure_statement% @gauge_increment_mean) :
    ∃ K : StructuralConstant μ, ∀ (S : Schedule μ) (I : Run P p S),
      (2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
      Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
      (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧ PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
        Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
      ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
      ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q) → ∀ l l' : I.Λ, labelWorld l=labelWorld l' →
      (∀ a ω, |(phasedRegistration I a l ω).1-(phasedRegistration I a l' ω).1|+
        |(phasedRegistration I a l ω).2-(phasedRegistration I a l' ω).2| ≤ 1) →
      Integrable (fun ω => phasedGauge hPF hp hMoment hμ I l' ω-phasedGauge hPF hp hMoment hμ I l ω-
      (Gauges.potential hPF hp hMoment hμ I l' ω-Gauges.potential hPF hp hMoment hμ I l ω)) (I.Q F) ∧
      (∫ ω, |phasedGauge hPF hp hMoment hμ I l' ω-phasedGauge hPF hp hMoment hμ I l ω-
      (Gauges.potential hPF hp hMoment hμ I l' ω-Gauges.potential hPF hp hMoment hμ I l ω)| ∂I.Q F) ≤ K.at I*I.β := by
  obtain ⟨K, hK⟩ := hfixed hPF hp hMoment hμ
  refine ⟨K, fun S I hside l l' hw hreg => ?_⟩
  exact Proofs.PilotPorts.phase_average_increment hPF hp hMoment hμ I hside.2.2.2.1.2.2.1 l l'
    fun π => hK S I hside π l l' hw fun a ω => hreg a (withPhases I π ω)

end AhlbergHoffman.Strict.R415.Closure
