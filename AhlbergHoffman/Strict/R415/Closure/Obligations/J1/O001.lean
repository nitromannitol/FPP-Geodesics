/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseAccess
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAudited.RoadCovariance
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J1.O076
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J1.O077
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Conditional form of `access_road_covariance` (covariance of the access roads under the completed
lattice shift): the measure-preserving and environment properties of the completed lattice shifts
are hypotheses. -/
theorem access_road_covariance_obligation
    (_hO076 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.measurePreserving_completedLatticeShift)
    (hO077 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.environment_completedLatticeShift) :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (_hPF : AhlbergHoffman.IsIIDWeights P F) (_hp : (1 : ℝ) < p) (_hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (_hμ : AhlbergHoffman.IsShapeNorm P μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S)
  (_hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (_hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (o : Fin (2 : ℕ)) (d : AhlbergHoffman.Strict.R415.Recipes.Access.Site)
  (l : AhlbergHoffman.Strict.R415.Recipes.Access.RoadLabel)
  (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
  ∀ᵐ (ω : I.Ω) ∂I.Q F,
    ∃ (k : ℤ),
      (∀ (j : ℤ),
          ((AhlbergHoffman.Strict.R415.Closure.RealizedAccess.road I o
                      (AhlbergHoffman.Strict.R415.Recipes.Access.shiftLabel l
                        (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.relativeSite o d))
                      (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)).1 :
                  (ℤ → ℤ × ℤ) × C(ℝ, ℝ)).1
              (j + k) =
            ((AhlbergHoffman.Strict.R415.Closure.RealizedAccess.road I o l
                        (AhlbergHoffman.Strict.R415.Closure.completedCoarseShift I (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.world o) d
                          (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω))).1 :
                    (ℤ → ℤ × ℤ) × C(ℝ, ℝ)).1
                j +
              AhlbergHoffman.Strict.R415.Integrator.siteDisplacement I d) ∧
        ∀ (u : ℝ),
          (((AhlbergHoffman.Strict.R415.Closure.RealizedAccess.road I o
                        (AhlbergHoffman.Strict.R415.Recipes.Access.shiftLabel l
                          (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.relativeSite o d))
                        (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)).1 :
                    (ℤ → ℤ × ℤ) × C(ℝ, ℝ)).2 :
                (a : ℝ) → ℝ)
              (u + (↑k : ℝ)) =
            (((AhlbergHoffman.Strict.R415.Closure.RealizedAccess.road I o l
                          (AhlbergHoffman.Strict.R415.Closure.completedCoarseShift I (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.world o) d
                            (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω))).1 :
                      (ℤ → ℤ × ℤ) × C(ℝ, ℝ)).2 :
                  (a : ℝ) → ℝ)
                u +
              (↑(AhlbergHoffman.Strict.R415.Recipes.Access.siteCoord
                    (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.relativeSite o d) l.family) :
                ℝ) := by
  intro P _ F _ p μ S hPF hp hMoment hAtom hμ I hdiv hfine o d l π
  exact Proofs.PilotAudited.ae_road_completedCoarseShift hPF I o d
    (fun ω => hO077 hPF I (RealizedAccess.world o) (Integrator.siteDisplacement I d) ω) l π

/-- Discharge the previously listed source lemmas. -/
theorem access_road_covariance :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (_hPF : AhlbergHoffman.IsIIDWeights P F) (_hp : (1 : ℝ) < p) (_hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (_hμ : AhlbergHoffman.IsShapeNorm P μ) (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S)
  (_hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (_hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (o : Fin (2 : ℕ)) (d : AhlbergHoffman.Strict.R415.Recipes.Access.Site)
  (l : AhlbergHoffman.Strict.R415.Recipes.Access.RoadLabel)
  (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
  ∀ᵐ (ω : I.Ω) ∂I.Q F,
    ∃ (k : ℤ),
      (∀ (j : ℤ),
          ((AhlbergHoffman.Strict.R415.Closure.RealizedAccess.road I o
                      (AhlbergHoffman.Strict.R415.Recipes.Access.shiftLabel l
                        (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.relativeSite o d))
                      (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)).1 :
                  (ℤ → ℤ × ℤ) × C(ℝ, ℝ)).1
              (j + k) =
            ((AhlbergHoffman.Strict.R415.Closure.RealizedAccess.road I o l
                        (AhlbergHoffman.Strict.R415.Closure.completedCoarseShift I (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.world o) d
                          (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω))).1 :
                    (ℤ → ℤ × ℤ) × C(ℝ, ℝ)).1
                j +
              AhlbergHoffman.Strict.R415.Integrator.siteDisplacement I d) ∧
        ∀ (u : ℝ),
          (((AhlbergHoffman.Strict.R415.Closure.RealizedAccess.road I o
                        (AhlbergHoffman.Strict.R415.Recipes.Access.shiftLabel l
                          (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.relativeSite o d))
                        (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)).1 :
                    (ℤ → ℤ × ℤ) × C(ℝ, ℝ)).2 :
                (a : ℝ) → ℝ)
              (u + (↑k : ℝ)) =
            (((AhlbergHoffman.Strict.R415.Closure.RealizedAccess.road I o l
                          (AhlbergHoffman.Strict.R415.Closure.completedCoarseShift I (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.world o) d
                            (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω))).1 :
                      (ℤ → ℤ × ℤ) × C(ℝ, ℝ)).2 :
                  (a : ℝ) → ℝ)
                u +
              (↑(AhlbergHoffman.Strict.R415.Recipes.Access.siteCoord
                    (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.relativeSite o d) l.family) :
                ℝ) :=
  access_road_covariance_obligation @AhlbergHoffman.Strict.R415.Closure.measurePreserving_completedLatticeShift @AhlbergHoffman.Strict.R415.Closure.environment_completedLatticeShift

end AhlbergHoffman.Strict.R415.Closure
