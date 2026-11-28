/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseAccess
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O007
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.AccessUAgree

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Conditional form of `local_U_agrees`: the local representative of the access envelope `U`
agrees with its physical formula. Measurability of the access envelope is a hypothesis. -/
theorem local_U_agrees_obligation
    (_hO007 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.measurable_access_envelope) :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (D : AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign)
  (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S) (_hH : (66 : ℕ) ≤ I.plan.H) (_hC : (100 : ℝ) ≤ I.plan.Cnet)
  (_hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (_hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (o : Fin (2 : ℕ)) (c : ℤ × ℤ) (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
  (fun (ω : I.Ω) =>
      AhlbergHoffman.Strict.R415.Closure.RealizedAccess.localU hPF hp hMoment hμ D I o c
        (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)) =ᵐ[I.Q F]
    fun (ω : I.Ω) =>
    AhlbergHoffman.Strict.R415.Closure.RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c
      (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) := by
  intro P _ F _ p μ S hPF hp hMoment _ hμ D I _ _ hdiv hfine o c π
  exact Proofs.PilotAccess.localU_ae_eq hPF hp hMoment hμ D I hdiv hfine o c π

/-- Discharge the previously listed source lemmas. -/
theorem local_U_agrees :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (D : AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign)
  (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S) (_hH : (66 : ℕ) ≤ I.plan.H) (_hC : (100 : ℝ) ≤ I.plan.Cnet)
  (_hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (_hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (o : Fin (2 : ℕ)) (c : ℤ × ℤ) (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
  (fun (ω : I.Ω) =>
      AhlbergHoffman.Strict.R415.Closure.RealizedAccess.localU hPF hp hMoment hμ D I o c
        (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)) =ᵐ[I.Q F]
    fun (ω : I.Ω) =>
    AhlbergHoffman.Strict.R415.Closure.RealizedAccess.accessEnvelope hPF hp hMoment hμ D I o c
      (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) :=
  local_U_agrees_obligation @AhlbergHoffman.Strict.R415.Closure.measurable_access_envelope

end AhlbergHoffman.Strict.R415.Closure
