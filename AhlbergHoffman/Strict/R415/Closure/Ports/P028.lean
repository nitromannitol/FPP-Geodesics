/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Ports.C001
public import AhlbergHoffman.Strict.R415.Closure.Ports.P013
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType

public import AhlbergHoffman.Strict.R415.Closure.Defs.PhasedAnalysis
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Realization
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCoupling.WorldLink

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

/-- Internal claim (`phased_world_link_law`) in the transport proof that transition links have the slot-link law. -/
theorem phased_world_link_law_obligation
    (_hC001 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.completed_row_coupling)
    (_hP013 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.phasedReference_periodStart)
    (I : Run P p S) (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (kind : WorldKind) (o : Fin 2) (i j : ℤ) (row : ℝ) :
    (I.Q F).map (fun ω => (phasedInfimum hPF hp hMoment hμ I
      (Gauges.worldKey kind o (i • I.periods o)) j row ω).toReal/I.β) =
    (I.Q F).map (fun ω => (phasedInfimum hPF hp hMoment hμ I
      (Gauges.worldKey WorldKind.primary o 0) (j-i) row ω).toReal/I.β) := by
  exact Proofs.PilotCoupling.world_link_law hPF hp hMoment hμ I hdiv kind o i j row

/-- Discharge the listed closed source lemmas. -/
theorem phased_world_link_law (I : Run P p S) (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (kind : WorldKind) (o : Fin 2) (i j : ℤ) (row : ℝ) :
    (I.Q F).map (fun ω => (phasedInfimum hPF hp hMoment hμ I
      (Gauges.worldKey kind o (i • I.periods o)) j row ω).toReal/I.β) =
    (I.Q F).map (fun ω => (phasedInfimum hPF hp hMoment hμ I
      (Gauges.worldKey WorldKind.primary o 0) (j-i) row ω).toReal/I.β) := by
  apply phased_world_link_law_obligation (_hC001 := @AhlbergHoffman.Strict.R415.Closure.completed_row_coupling) (_hP013 := @AhlbergHoffman.Strict.R415.Closure.phasedReference_periodStart)
  all_goals assumption

end AhlbergHoffman.Strict.R415.Closure
