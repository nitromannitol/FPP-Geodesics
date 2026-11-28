/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseAccess
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J1.O001
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J1.O002
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J1.O003
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O014
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J5.O031
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J5.O032Parts
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.RewardLaws

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Conditional form of `reward_template_laws`: the template rewards at two sparse sites have the
same law. The charge covariance (`charge_covariance`) and the measure-preserving coarse shift are
premises. The proof uses phase locality of `reward` (its kernel keeps only the keys around `z`),
`completedCoarseShift (withPhases π ω) = withPhases π' (completedCoarseShift ω)` with `π'` agreeing
with `π` on the template keys, and transport of the a.e. equality of the local reward through the
shift. -/
theorem reward_template_laws_obligation
    (_hO001 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.access_road_covariance)
    (_hO002 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.access_marked_gauge_covariance)
    (hO003 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.raw_tunnel_covariance)
    (hO014 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.local_reward_agrees_source)
    (_hO031 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.compatible_sparse_templates)
    (hO032c : closure_statement% @AhlbergHoffman.Strict.R415.Closure.charge_covariance)
    (hO076 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.measurePreserving_completedCoarseShift) :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S) (_hH : (66 : ℕ) ≤ I.plan.H)
  (_hC : (100 : ℝ) ≤ I.plan.Cnet)
  (_hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (_hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (o : Fin (2 : ℕ)) (m : ℕ) (_hm : (4 : ℕ) ≤ m),
  have D := AhlbergHoffman.Strict.R415.Closure.sourceDesign p I.plan.g o I.plan.H m;
  have Sp := AhlbergHoffman.Strict.R415.Closure.corridorSpacing D I.plan.H;
  ∀ (v : Fin (2 : ℕ) → Fin (↑Sp : ℕ))
    (ν :
      Fin ((2 : ℕ) * AhlbergHoffman.Strict.R415.Closure.RealizedAccess.testRadius D I.plan.H + (1 : ℕ)) →
        Fin (↑I.plan.phaseSize : ℕ))
    (t : Fin D.τ) (w w' : AhlbergHoffman.Strict.R415.Recipes.Access.Site),
    ProbabilityTheory.IdentDistrib
      (AhlbergHoffman.Strict.R415.Closure.rewardTemplate hPF hp hMoment hμ D I o ν
        (AhlbergHoffman.Strict.R415.Recipes.Access.sparseSite Sp v w) t)
      (AhlbergHoffman.Strict.R415.Closure.rewardTemplate hPF hp hMoment hμ D I o ν
        (AhlbergHoffman.Strict.R415.Recipes.Access.sparseSite Sp v w') t)
      (I.Q F) (I.Q F) := by
  intro P _ F _ p μ S hPF hp hMoment hAtom hμ I hH hC hdiv hfine o m hm D Sp v ν t w w'
  have hz := Proofs.PilotAccess.add_relativeSite_relativeSite o
    (Recipes.Access.sparseSite Sp v w) (Recipes.Access.sparseSite Sp v w')
  set d := RealizedAccess.relativeSite o
    (Recipes.Access.sparseSite Sp v w' - Recipes.Access.sparseSite Sp v w) with hd
  rw [← hz]
  exact (Proofs.PilotAccess.reward_template_laws_of hPF hp hMoment hμ D I o ν t
    (Recipes.Access.sparseSite Sp v w) d
    (fun z π => hO014 hPF hp hMoment hAtom hμ I hH hC hdiv hfine o m z t π)
    (fun π => hO003 hPF hp hMoment hAtom hμ I hdiv hfine o d (Recipes.Access.sparseSite Sp v w)
      (D.type t) π)
    (fun π => hO032c hPF hp hMoment hAtom hμ I hdiv hfine D o d (Recipes.Access.sparseSite Sp v w)
      (D.type t) π)
    (hO076 hPF I (RealizedAccess.world o) d)).symm

/-- Discharge the previously listed source lemmas. -/
theorem reward_template_laws :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S) (_hH : (66 : ℕ) ≤ I.plan.H)
  (_hC : (100 : ℝ) ≤ I.plan.Cnet)
  (_hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (_hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (o : Fin (2 : ℕ)) (m : ℕ) (_hm : (4 : ℕ) ≤ m),
  have D := AhlbergHoffman.Strict.R415.Closure.sourceDesign p I.plan.g o I.plan.H m;
  have Sp := AhlbergHoffman.Strict.R415.Closure.corridorSpacing D I.plan.H;
  ∀ (v : Fin (2 : ℕ) → Fin (↑Sp : ℕ))
    (ν :
      Fin ((2 : ℕ) * AhlbergHoffman.Strict.R415.Closure.RealizedAccess.testRadius D I.plan.H + (1 : ℕ)) →
        Fin (↑I.plan.phaseSize : ℕ))
    (t : Fin D.τ) (w w' : AhlbergHoffman.Strict.R415.Recipes.Access.Site),
    ProbabilityTheory.IdentDistrib
      (AhlbergHoffman.Strict.R415.Closure.rewardTemplate hPF hp hMoment hμ D I o ν
        (AhlbergHoffman.Strict.R415.Recipes.Access.sparseSite Sp v w) t)
      (AhlbergHoffman.Strict.R415.Closure.rewardTemplate hPF hp hMoment hμ D I o ν
        (AhlbergHoffman.Strict.R415.Recipes.Access.sparseSite Sp v w') t)
      (I.Q F) (I.Q F) :=
  reward_template_laws_obligation @AhlbergHoffman.Strict.R415.Closure.access_road_covariance @AhlbergHoffman.Strict.R415.Closure.access_marked_gauge_covariance @AhlbergHoffman.Strict.R415.Closure.raw_tunnel_covariance @AhlbergHoffman.Strict.R415.Closure.local_reward_agrees_source @AhlbergHoffman.Strict.R415.Closure.compatible_sparse_templates
    @AhlbergHoffman.Strict.R415.Closure.charge_covariance
    @AhlbergHoffman.Strict.R415.Closure.measurePreserving_completedCoarseShift

end AhlbergHoffman.Strict.R415.Closure
