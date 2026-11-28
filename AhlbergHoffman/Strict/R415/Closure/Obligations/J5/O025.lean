/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseAccess
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2.CorridorTerms
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O006
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O011
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J4.O024
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J5.O025Parts

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Conditional form of `integrable_corridor_terms`. The entry and exit terms attach to the
h-face exterior; their integrability is `integrable_detour_terms`. -/
theorem integrable_corridor_terms_obligation
    (_hO006 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.gauge_increment_mean)
    (_hO011 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.access_envelope_mean)
    (_hO024 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.exterior_detours_exist)
    (hO025b : closure_statement% @AhlbergHoffman.Strict.R415.Closure.integrable_detour_terms) :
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
  ∀ (v : Fin (2 : ℕ) → Fin (↑Sp : ℕ)) (t : Fin D.τ)
    (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ))
    (e : AhlbergHoffman.Strict.R415.Recipes.Access.CorridorTerm),
    MeasureTheory.Integrable
      (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π e) (I.Q F)) := by
  intro P _ F _ p μ S hPF hp hMoment hAtom hμ I hH hC hRun hdiv hfine o m hm D Sp v t π e
  have hroad := Proofs.PilotCorridors2.integrable_rawTerm hPF hp hMoment hμ I hfine o
    D (D.type t) Sp v π
  have hdet := hO025b hPF hp hMoment hAtom hμ I hH hC hRun hdiv hfine o m hm v t π
  cases e with
  | entry w => exact (hdet w).1
  | exit w => exact (hdet w).2
  | segA k l => exact hroad _ (fun w => ⟨by simp, by simp⟩)
  | segB l k => exact hroad _ (fun w => ⟨by simp, by simp⟩)
  | turn k l => exact hroad _ (fun w => ⟨by simp, by simp⟩)

/-- Discharge the previously listed source lemmas. -/
theorem integrable_corridor_terms :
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
  ∀ (v : Fin (2 : ℕ) → Fin (↑Sp : ℕ)) (t : Fin D.τ)
    (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ))
    (e : AhlbergHoffman.Strict.R415.Recipes.Access.CorridorTerm),
    MeasureTheory.Integrable
      (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π e) (I.Q F)) :=
  integrable_corridor_terms_obligation @AhlbergHoffman.Strict.R415.Closure.gauge_increment_mean @AhlbergHoffman.Strict.R415.Closure.access_envelope_mean @AhlbergHoffman.Strict.R415.Closure.exterior_detours_exist
    @AhlbergHoffman.Strict.R415.Closure.integrable_detour_terms

end AhlbergHoffman.Strict.R415.Closure
