/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseAccess
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAudited.TunnelCovariance
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J1.O001
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J1.O002
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Conditional form of `raw_tunnel_covariance` (covariance of the raw tunnel costs): the
covariance of the access roads and of the access marked gauges are hypotheses. -/
theorem raw_tunnel_covariance_obligation
    (hO001 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.access_road_covariance)
    (hO002 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.access_marked_gauge_covariance) :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S)
  (_hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (_hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (o : Fin (2 : ℕ)) (d z : AhlbergHoffman.Strict.R415.Recipes.Access.Site)
  (ty : AhlbergHoffman.Strict.R415.Recipes.Access.TestType)
  (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
  (fun (ω : I.Ω) =>
      AhlbergHoffman.Strict.R415.Closure.RealizedAccess.improvement hPF hp hMoment hμ I o ty
        (z + AhlbergHoffman.Strict.R415.Closure.RealizedAccess.relativeSite o d)
        (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)) =ᵐ[I.Q F]
    fun (ω : I.Ω) =>
    AhlbergHoffman.Strict.R415.Closure.RealizedAccess.improvement hPF hp hMoment hμ I o ty z
      (AhlbergHoffman.Strict.R415.Closure.completedCoarseShift I (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.world o) d
        (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)) := by
  intro P _ F _ p μ S hPF hp hMoment hAtom hμ I hdiv hfine o d z ty π
  exact Proofs.PilotAudited.ae_improvement_ccs hPF hp hMoment hμ I o d z ty π
    (fun ω => environment_completedLatticeShift hPF I (RealizedAccess.world o)
      (Integrator.siteDisplacement I d) ω)
    (fun l => hO001 hPF hp hMoment hAtom hμ I hdiv hfine o d l π)
    (fun l k => hO002 hPF hp hMoment hAtom hμ I hdiv hfine o d l k π)

/-- Discharge the previously listed source lemmas. -/
theorem raw_tunnel_covariance :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S)
  (_hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (_hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (o : Fin (2 : ℕ)) (d z : AhlbergHoffman.Strict.R415.Recipes.Access.Site)
  (ty : AhlbergHoffman.Strict.R415.Recipes.Access.TestType)
  (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
  (fun (ω : I.Ω) =>
      AhlbergHoffman.Strict.R415.Closure.RealizedAccess.improvement hPF hp hMoment hμ I o ty
        (z + AhlbergHoffman.Strict.R415.Closure.RealizedAccess.relativeSite o d)
        (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)) =ᵐ[I.Q F]
    fun (ω : I.Ω) =>
    AhlbergHoffman.Strict.R415.Closure.RealizedAccess.improvement hPF hp hMoment hμ I o ty z
      (AhlbergHoffman.Strict.R415.Closure.completedCoarseShift I (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.world o) d
        (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)) :=
  raw_tunnel_covariance_obligation @AhlbergHoffman.Strict.R415.Closure.access_road_covariance @AhlbergHoffman.Strict.R415.Closure.access_marked_gauge_covariance

end AhlbergHoffman.Strict.R415.Closure
