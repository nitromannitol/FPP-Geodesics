/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseAccess
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2.ClockExterior
@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- **The clock-distance exterior windows of `sourceDesign`**: almost surely, for every test type
and every site, the clock of the incoming road at its entry exterior parameter is below the
center level of the entry cell minus the window, and the clock of the outgoing road at its exit
exterior parameter is above the center level of the exit cell plus the window. -/
theorem clock_exterior_windows :
    (∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (_hPF : AhlbergHoffman.IsIIDWeights P F) (_hp : (1 : ℝ) < p) (_hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (_hμ : AhlbergHoffman.IsShapeNorm P μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S) (_hH : (66 : ℕ) ≤ I.plan.H)
  (_hC : (100 : ℝ) ≤ I.plan.Cnet)
  (_hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (_hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (o : Fin (2 : ℕ)) (m : ℕ) (_hm : (4 : ℕ) ≤ m),
  have D := AhlbergHoffman.Strict.R415.Closure.sourceDesign p I.plan.g o I.plan.H m;
  have _Sp := AhlbergHoffman.Strict.R415.Closure.corridorSpacing D I.plan.H;
  ∀ (t : Fin D.τ) (z : AhlbergHoffman.Strict.R415.Recipes.Access.Site)
    (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
    ∀ᵐ (ω : I.Ω) ∂I.Q F,
      have ξ := AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω;
      have ty := D.type t;
      have l := AhlbergHoffman.Strict.R415.Recipes.Access.shiftLabel ty.incoming z;
      have r := AhlbergHoffman.Strict.R415.Recipes.Access.shiftLabel ty.outgoing z;
      (((AhlbergHoffman.Strict.R415.Closure.RealizedAccess.road I o l ξ).1 : (ℤ → ℤ × ℤ) × C(ℝ, ℝ)).2 : (a : ℝ) → ℝ)
            (↑(AhlbergHoffman.Strict.R415.Closure.RealizedAccess.clockExterior D I o ty z Bool.false ξ) : ℝ) <
          AhlbergHoffman.Strict.R415.Closure.RealizedAccess.centerLevel I o l
              (ty.inCell + AhlbergHoffman.Strict.R415.Recipes.Access.siteVec z) ξ -
            (↑ty.window : ℝ) ∧
        AhlbergHoffman.Strict.R415.Closure.RealizedAccess.centerLevel I o r
              (ty.outCell + AhlbergHoffman.Strict.R415.Recipes.Access.siteVec z) ξ +
            (↑ty.window : ℝ) <
          (((AhlbergHoffman.Strict.R415.Closure.RealizedAccess.road I o r ξ).1 : (ℤ → ℤ × ℤ) × C(ℝ, ℝ)).2 : (a : ℝ) → ℝ)
            (↑(AhlbergHoffman.Strict.R415.Closure.RealizedAccess.clockExterior D I o ty z Bool.true ξ) : ℝ)) := by
  intro P _ F _ p μ S hPF hp hMoment hAtom hμ I hH hC hdiv hfine o m hm
  exact fun t z π => Filter.Eventually.of_forall fun ω =>
    Proofs.PilotCorridors2.clockExterior_windows_source I o m t z
      (Recipes.Access.withPhases I π ω)

end AhlbergHoffman.Strict.R415.Closure
