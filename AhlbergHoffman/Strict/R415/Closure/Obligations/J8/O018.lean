/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseAccess
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O009
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O010
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J8.O016
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.CutIndependence

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Conditional form of `independent_cut_candidates`. -/
theorem independent_cut_candidates_obligation
    (_hO009 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.local_U_agrees)
    (_hO010 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.local_V_agrees)
    (hO016 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.measurable_cut_objective) :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (D : AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign)
  (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S) (_hH : (66 : ℕ) ≤ I.plan.H) (_hC : (100 : ℝ) ≤ I.plan.Cnet)
  (_hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (_hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (_hsep :
    (2 : ℕ) *
        (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.envelopeRadius D I.plan.H + D.supportRadius + (2 : ℕ)) ≤
      D.separation)
  (o : Fin (2 : ℕ)) (c : ℤ × ℤ)
  (J : Fin (↑D.candidates : ℕ) → Fin (AhlbergHoffman.Strict.R415.Recipes.Access.markOffsets D.markRadius).card)
  (_hJ : J ∈ AhlbergHoffman.Strict.R415.Recipes.Access.separatedTuples D)
  (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
  ProbabilityTheory.iIndepFun
    (fun (j : Fin (↑D.candidates : ℕ)) (ω : I.Ω) =>
      AhlbergHoffman.Strict.R415.Closure.RealizedAccess.objective hPF hp hMoment hμ D I o
        (c + AhlbergHoffman.Strict.R415.Recipes.Access.markOffset D.markRadius (J j))
        (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω))
    (I.Q F) := by
  intro P _ F _ p μ S hPF hp hMoment hAtom hμ D I hH hC hdiv hfine hsep o c J hJ π
  exact Proofs.PilotAccess.objective_iIndepFun hPF hp hMoment hμ D I o
    (fun c' => hO016 hPF hp hMoment hAtom hμ D I o c') hsep c hJ π

/-- Discharge the previously listed source lemmas. -/
theorem independent_cut_candidates :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (D : AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign)
  (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S) (_hH : (66 : ℕ) ≤ I.plan.H) (_hC : (100 : ℝ) ≤ I.plan.Cnet)
  (_hdiv : AhlbergHoffman.Strict.R415.Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (↑I.n : ℕ))
  (_hfine : (100 : ℝ) * ((1 : ℝ) + ‖(↑I.plan.g.frame : AhlbergHoffman.Plane →L[ℝ] Fin (2 : ℕ) → ℝ)‖) ≤ (↑(↑I.n : ℕ) : ℝ))
  (_hsep :
    (2 : ℕ) *
        (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.envelopeRadius D I.plan.H + D.supportRadius + (2 : ℕ)) ≤
      D.separation)
  (o : Fin (2 : ℕ)) (c : ℤ × ℤ)
  (J : Fin (↑D.candidates : ℕ) → Fin (AhlbergHoffman.Strict.R415.Recipes.Access.markOffsets D.markRadius).card)
  (_hJ : J ∈ AhlbergHoffman.Strict.R415.Recipes.Access.separatedTuples D)
  (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
  ProbabilityTheory.iIndepFun
    (fun (j : Fin (↑D.candidates : ℕ)) (ω : I.Ω) =>
      AhlbergHoffman.Strict.R415.Closure.RealizedAccess.objective hPF hp hMoment hμ D I o
        (c + AhlbergHoffman.Strict.R415.Recipes.Access.markOffset D.markRadius (J j))
        (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω))
    (I.Q F) :=
  independent_cut_candidates_obligation @AhlbergHoffman.Strict.R415.Closure.local_U_agrees @AhlbergHoffman.Strict.R415.Closure.local_V_agrees @AhlbergHoffman.Strict.R415.Closure.measurable_cut_objective

end AhlbergHoffman.Strict.R415.Closure
