/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseAccess
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors3.HFaceIntegrable

/-! # Integrability of the entry and exit corridor terms

The entry and exit terms are the exterior detours from the corridor portals to the h-face
exterior vertices (`RealizedAccess.exterior`). The argument dominates each detour, on the
tracking event, by finitely many fixed exterior walks
and the two gauges, using deterministic bounds of the exterior vertex and its clock.
With the h-face exterior, on the
tracking event the exterior clock is the nominal level clock `exteriorClock` up to the tracking error
(`PilotCorridors.exterior_false_eq`), a deterministic number whose size depends on `1/a`, `1/b`.
-/

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- **Integrability of the detour terms** (`integrable_detour_terms`). -/
theorem integrable_detour_terms_obligation :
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
    (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)) (w : AhlbergHoffman.Strict.R415.Recipes.Access.Site),
    MeasureTheory.Integrable
        (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π (AhlbergHoffman.Strict.R415.Recipes.Access.CorridorTerm.entry w)) (I.Q F) ∧
      MeasureTheory.Integrable
        (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π (AhlbergHoffman.Strict.R415.Recipes.Access.CorridorTerm.exit w)) (I.Q F)) := by
  intro P _ F _ p μ S hPF hp hMoment hAtom hμ I hH hC hRun hdiv hfine o m hm
  exact fun v t π w =>
    Proofs.PilotCorridors3.integrable_detour_terms_hface hPF hp hMoment hμ I hdiv hfine o _ _ _ _ v
      π w

/-- Discharge (no source premises). -/
theorem integrable_detour_terms :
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
    (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)) (w : AhlbergHoffman.Strict.R415.Recipes.Access.Site),
    MeasureTheory.Integrable
        (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π (AhlbergHoffman.Strict.R415.Recipes.Access.CorridorTerm.entry w)) (I.Q F) ∧
      MeasureTheory.Integrable
        (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.rawTerm hPF hp hMoment hμ D I o (D.type t) Sp v π (AhlbergHoffman.Strict.R415.Recipes.Access.CorridorTerm.exit w)) (I.Q F)) :=
  integrable_detour_terms_obligation

end AhlbergHoffman.Strict.R415.Closure
