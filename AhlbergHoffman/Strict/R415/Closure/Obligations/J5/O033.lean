/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseAccess
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2.CollectionMean
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O014
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O015
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J5.O026
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J5.O027
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J5.O029
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J5.O030
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J5.O031
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J5.O032
public import AhlbergHoffman.Strict.R415.Closure.Defs.CorridorBudgets
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Conditional form of `collection_maximum_mean`. The corridor and endpoint budgets are the
constants chosen from the restated corridor and endpoint mean bounds (`corridorMeanBudget`,
`endpointMeanBudget`, in `Defs.CorridorBudgets`); the proof uses their spec lemmas. -/
theorem collection_maximum_mean_obligation
    (hO014 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.local_reward_agrees_source)
    (hO015 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.measurable_local_reward)
    (hO026 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.corridor_terms_unobserved)
    (_hO027 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.corridor_terms_mean)
    (_hO029 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.corridor_endpoint_signed_mean)
    (hO030 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.physical_collection_comparison)
    (hO031 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.compatible_sparse_templates)
    (_hO032 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.reward_template_laws) :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S) (_hH : (66 : ℕ) ≤ I.plan.H)
  (_hC : (100 : ℝ) ≤ I.plan.Cnet)
  (_hRun : (2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
      AhlbergHoffman.Strict.R415.Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
      (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧
        AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
        AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
      ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
      ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q))
  (_hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (_hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (o : Fin (2 : ℕ)) (m : ℕ) (_hm : (4 : ℕ) ≤ m),
  have D := AhlbergHoffman.Strict.R415.Closure.sourceDesign p I.plan.g o I.plan.H m;
  have Sp := AhlbergHoffman.Strict.R415.Closure.corridorSpacing D I.plan.H;
  ∀ (v : Fin (2 : ℕ) → Fin (↑Sp : ℕ))
    (ν :
      Fin ((2 : ℕ) * AhlbergHoffman.Strict.R415.Closure.RealizedAccess.testRadius D I.plan.H + (1 : ℕ)) →
        Fin (↑I.plan.phaseSize : ℕ))
    (t : Fin D.τ) (L : ℝ),
    (1 : ℝ) ≤ L →
      ∀ (x : AhlbergHoffman.Strict.R415.P4.Plane),
        ∫⁻ (ω : I.Ω),
            (↑(AhlbergHoffman.Strict.R415.P4.collectionMaximum AhlbergHoffman.Strict.R415.Recipes.Access.siteLattice
                  (fun (w : ↥AhlbergHoffman.Strict.R415.Recipes.Access.siteLattice) =>
                    AhlbergHoffman.Strict.R415.Closure.rewardTemplate hPF hp hMoment hμ D I o ν
                      (AhlbergHoffman.Strict.R415.Recipes.Access.sparseSite Sp v w) t)
                  AhlbergHoffman.Strict.R415.Recipes.Access.quadrant (1 : ℝ) L x ω) :
              ENNReal) ∂I.Q F ≤
          ENNReal.ofReal
            ((10 : ℝ) * AhlbergHoffman.Strict.R415.Closure.corridorMeanBudget hPF hp hMoment hμ
                  I.plan.H I.plan.Cnet m I.f D * L +
                (20 : ℝ) * AhlbergHoffman.Strict.R415.Closure.corridorMeanBudget hPF hp hMoment hμ
                  I.plan.H I.plan.Cnet m I.f D +
              AhlbergHoffman.Strict.R415.Closure.endpointMeanBudget hPF hp hMoment hμ
                I.plan.H I.plan.Cnet I.f)) := by
  intro P _ F _ p μ S hPF hp hMoment hAtom hμ I hH hC hRun hdiv hfine o m hm D Sp v ν t L hL x
  obtain ⟨π, hπ⟩ := hO031 hPF hp hMoment hAtom hμ I hH hC hdiv hfine o m hm v ν
  obtain ⟨C, -, hCU⟩ := access_envelope_mean hPF hp hMoment hAtom hμ
    (sourceDesign p I.plan.g o I.plan.H m) I.plan.H I.plan.Cnet hH hC
  have hCc : 0 ≤ corridorMeanBudget hPF hp hMoment hμ I.plan.H I.plan.Cnet m I.f
      (sourceDesign p I.plan.g o I.plan.H m) :=
    (corridorMeanBudget_pos hPF hp hMoment hμ _ _ _ _ _).le
  have hbound := Proofs.PilotCorridors2.collection_mean_of hPF hp hMoment hμ
    (sourceDesign p I.plan.g o I.plan.H m) I o v ν t (by linarith) x π hπ
    (fun z => hO015 hPF hp hMoment hAtom hμ _ I o z t)
    (fun c => measurable_access_envelope hPF hp hMoment hAtom hμ _ I o c)
    (fun c => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hCU S I rfl rfl hRun hdiv hfine o c π))
    (fun z => hO014 hPF hp hMoment hAtom hμ I hH hC hdiv hfine o m z t π)
    (fun e => integrable_corridor_terms hPF hp hMoment hAtom hμ I hH hC hRun hdiv hfine o m hm v t
      π e)
    (fun e => hO026 hPF hp hMoment hAtom hμ I hH hC hRun hdiv hfine o m hm v t π e) hCc
    (fun e => corridorMeanBudget_spec hPF hp hMoment hμ hAtom I hH hC hRun hdiv hfine o m hm v t
      π e)
    (integrable_corridor_endpoint hPF hp hMoment hAtom hμ I hH hC hdiv hfine o m hm v π L hL x)
    (endpointMeanBudget_spec hPF hp hMoment hμ hAtom I hH hC hRun hdiv hfine o m hm v π L hL x)
    (hO030 hPF hp hMoment hAtom hμ I hH hC hdiv hfine o m hm v t π L hL x)
  refine hbound.trans (ENNReal.ofReal_le_ofReal ?_)
  have hcount := Recipes.Access.corridorCount_le (by linarith : (0 : ℝ) ≤ L) x
  have hmul := mul_le_mul_of_nonneg_right hcount hCc
  linarith

/-- Discharge the previously listed source lemmas. -/
theorem collection_maximum_mean :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S) (_hH : (66 : ℕ) ≤ I.plan.H)
  (_hC : (100 : ℝ) ≤ I.plan.Cnet)
  (_hRun : (2 ≤ (I.plan.links : ℕ) ∧ I.plan.g.s = I.request.s ∧
      AhlbergHoffman.Strict.R415.Recipes.Primary.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
      (64 ≤ I.plan.H ∧ 100 ≤ I.plan.Cnet ∧
        AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ) ∧
        AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.scaleThreshold I.plan ≤ I.n) ∧
      ‖I.plan.g.frame.toContinuousLinearMap‖/(I.n : ℝ) ≤ (I.plan.g.s : ℝ)/1000 ∧
      ∃ q : ℤ, (I.plan.g.s : ℚ)*((I.plan.phaseSize : ℕ) : ℚ)=128*q))
  (_hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (_hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (o : Fin (2 : ℕ)) (m : ℕ) (_hm : (4 : ℕ) ≤ m),
  have D := AhlbergHoffman.Strict.R415.Closure.sourceDesign p I.plan.g o I.plan.H m;
  have Sp := AhlbergHoffman.Strict.R415.Closure.corridorSpacing D I.plan.H;
  ∀ (v : Fin (2 : ℕ) → Fin (↑Sp : ℕ))
    (ν :
      Fin ((2 : ℕ) * AhlbergHoffman.Strict.R415.Closure.RealizedAccess.testRadius D I.plan.H + (1 : ℕ)) →
        Fin (↑I.plan.phaseSize : ℕ))
    (t : Fin D.τ) (L : ℝ),
    (1 : ℝ) ≤ L →
      ∀ (x : AhlbergHoffman.Strict.R415.P4.Plane),
        ∫⁻ (ω : I.Ω),
            (↑(AhlbergHoffman.Strict.R415.P4.collectionMaximum AhlbergHoffman.Strict.R415.Recipes.Access.siteLattice
                  (fun (w : ↥AhlbergHoffman.Strict.R415.Recipes.Access.siteLattice) =>
                    AhlbergHoffman.Strict.R415.Closure.rewardTemplate hPF hp hMoment hμ D I o ν
                      (AhlbergHoffman.Strict.R415.Recipes.Access.sparseSite Sp v w) t)
                  AhlbergHoffman.Strict.R415.Recipes.Access.quadrant (1 : ℝ) L x ω) :
              ENNReal) ∂I.Q F ≤
          ENNReal.ofReal
            ((10 : ℝ) * AhlbergHoffman.Strict.R415.Closure.corridorMeanBudget hPF hp hMoment hμ
                  I.plan.H I.plan.Cnet m I.f D * L +
                (20 : ℝ) * AhlbergHoffman.Strict.R415.Closure.corridorMeanBudget hPF hp hMoment hμ
                  I.plan.H I.plan.Cnet m I.f D +
              AhlbergHoffman.Strict.R415.Closure.endpointMeanBudget hPF hp hMoment hμ
                I.plan.H I.plan.Cnet I.f)) :=
  collection_maximum_mean_obligation @AhlbergHoffman.Strict.R415.Closure.local_reward_agrees_source @AhlbergHoffman.Strict.R415.Closure.measurable_local_reward @AhlbergHoffman.Strict.R415.Closure.corridor_terms_unobserved @AhlbergHoffman.Strict.R415.Closure.corridor_terms_mean @AhlbergHoffman.Strict.R415.Closure.corridor_endpoint_signed_mean @AhlbergHoffman.Strict.R415.Closure.physical_collection_comparison @AhlbergHoffman.Strict.R415.Closure.compatible_sparse_templates @AhlbergHoffman.Strict.R415.Closure.reward_template_laws

end AhlbergHoffman.Strict.R415.Closure
