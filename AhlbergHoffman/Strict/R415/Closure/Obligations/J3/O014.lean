/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseAccess
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O009
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O013
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.RewardAgree

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Conditional form of `local_reward_agrees`: agreement of the local tunnel reward with
`rawReward`. -/
theorem local_reward_agrees_obligation
    (_hO009 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.local_U_agrees)
    (_hO013 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.measurable_tunnel_infimum) :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (D : AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign)
  (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S) (_hH : (66 : ℕ) ≤ I.plan.H) (_hC : (100 : ℝ) ≤ I.plan.Cnet)
  (_hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (_hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (o : Fin (2 : ℕ)) (z : AhlbergHoffman.Strict.R415.Recipes.Access.Site) (t : Fin D.τ)
  (_hmargin : 8 * I.plan.H + 2 * (D.type t).window + 100 ≤ D.margin)
  (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
  (fun (ω : I.Ω) =>
      AhlbergHoffman.Strict.R415.Closure.RealizedAccess.reward hPF hp hMoment hμ D I o z t
        (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)) =ᵐ[I.Q F]
    fun (ω : I.Ω) =>
    AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawReward hPF hp hMoment hμ D I o z t
      (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) := by
  intro P _ F _ p μ S hPF hp hMoment _ hμ D I _ _ hdiv hfine o z t hmargin π
  exact Proofs.PilotAccess.reward_ae_eq hPF hp hMoment hμ D I hdiv hfine o z t hmargin π

/-- Discharge the previously listed source lemmas. -/
theorem local_reward_agrees :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (D : AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign)
  (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S) (_hH : (66 : ℕ) ≤ I.plan.H) (_hC : (100 : ℝ) ≤ I.plan.Cnet)
  (_hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (_hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (o : Fin (2 : ℕ)) (z : AhlbergHoffman.Strict.R415.Recipes.Access.Site) (t : Fin D.τ)
  (_hmargin : 8 * I.plan.H + 2 * (D.type t).window + 100 ≤ D.margin)
  (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
  (fun (ω : I.Ω) =>
      AhlbergHoffman.Strict.R415.Closure.RealizedAccess.reward hPF hp hMoment hμ D I o z t
        (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)) =ᵐ[I.Q F]
    fun (ω : I.Ω) =>
    AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawReward hPF hp hMoment hμ D I o z t
      (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω) :=
  local_reward_agrees_obligation @AhlbergHoffman.Strict.R415.Closure.local_U_agrees @AhlbergHoffman.Strict.R415.Closure.measurable_tunnel_infimum

/-- The actual source design satisfies the window margin of `local_reward_agrees`.
This is an arithmetic adapter. -/
theorem local_reward_agrees_source
    {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] {p : ℝ} {μ : PlaneNorm}
    {S : Integrator.Schedule μ} (hPF : IsIIDWeights P F) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞)
    (hAtom : F {Strict.weightEssInf F} < 1/2) (hμ : IsShapeNorm P μ)
    (I : Integrator.Run P p S) (hH : 66 ≤ I.plan.H) (hC : 100 ≤ I.plan.Cnet)
    (hdiv : Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100*(1+‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ (I.n : ℝ))
    (o : Fin 2) (m : ℕ) (z : Recipes.Access.Site)
    (t : Fin (sourceDesign p I.plan.g o I.plan.H m).τ)
    (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    (fun ω => RealizedAccess.reward hPF hp hMoment hμ
      (sourceDesign p I.plan.g o I.plan.H m) I o z t (Recipes.Access.withPhases I π ω)) =ᵐ[I.Q F]
    fun ω => RealizedAccess.rawReward hPF hp hMoment hμ
      (sourceDesign p I.plan.g o I.plan.H m) I o z t (Recipes.Access.withPhases I π ω) := by
  apply local_reward_agrees hPF hp hMoment hAtom hμ _ I hH hC hdiv hfine o z t
  change 8 * I.plan.H + 2 * 2 + 100 ≤ 100 * (8 * I.plan.H + 21)
  omega

end AhlbergHoffman.Strict.R415.Closure
