/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseAccess
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O007
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O013
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.RewardMeasurable

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Conditional form of `measurable_local_reward` (measurability of the local reward). -/
theorem measurable_local_reward_obligation
    (hO007 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.measurable_access_envelope)
    (hO013 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.measurable_tunnel_infimum) :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (D : AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign)
  (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S) (o : Fin (2 : ℕ))
  (z : AhlbergHoffman.Strict.R415.Recipes.Access.Site) (t : Fin D.τ),
  Measurable (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.reward hPF hp hMoment hμ D I o z t) := by
  intro P _ F _ p μ S hPF hp hMoment hAtom hμ D I o z t
  exact Proofs.PilotAccess.measurable_reward hPF hp hMoment hμ D I o z t
    (fun c => hO007 hPF hp hMoment hAtom hμ D I o c)
    (fun ty z => hO013 hPF hp hMoment hAtom hμ I o ty z)

/-- Discharge the previously listed source lemmas. -/
theorem measurable_local_reward :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (D : AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign)
  (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S) (o : Fin (2 : ℕ))
  (z : AhlbergHoffman.Strict.R415.Recipes.Access.Site) (t : Fin D.τ),
  Measurable (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.reward hPF hp hMoment hμ D I o z t) :=
  measurable_local_reward_obligation @AhlbergHoffman.Strict.R415.Closure.measurable_access_envelope @AhlbergHoffman.Strict.R415.Closure.measurable_tunnel_infimum

end AhlbergHoffman.Strict.R415.Closure
