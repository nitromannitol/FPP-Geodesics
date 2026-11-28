/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseAccess
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J8.O018
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCuts.CandidateTail

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Conditional form of `selected_cut_power_tail`. -/
theorem selected_cut_power_tail_obligation
    (hO018 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.independent_cut_candidates) :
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
  (_hne : (AhlbergHoffman.Strict.R415.Recipes.Access.separatedTuples D).Nonempty) (o : Fin (2 : ℕ)) (c : ℤ × ℤ) (A t : ℝ)
  (_hA : (0 : ℝ) ≤ A) (_ht : (0 : ℝ) < t)
  (_hmean :
    ∀ (d : ℤ × ℤ) (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
      MeasureTheory.Integrable
          (fun (ω : I.Ω) =>
            (↑(AhlbergHoffman.Strict.R415.Closure.RealizedAccess.objective hPF hp hMoment hμ D I o d
                  (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)) :
              ℝ))
          (I.Q F) ∧
        ∫ (ω : I.Ω),
            (↑(AhlbergHoffman.Strict.R415.Closure.RealizedAccess.objective hPF hp hMoment hμ D I o d
                  (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)) :
              ℝ) ∂I.Q F ≤
          A)
  (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
  (I.Q F : (a : Set I.Ω) → ENNReal)
      {ω : I.Ω |
        t <
          (↑(AhlbergHoffman.Strict.R415.Closure.RealizedAccess.markError hPF hp hMoment hμ D I o c
                (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)) :
            ℝ)} ≤
    ENNReal.ofReal
      ((↑(AhlbergHoffman.Strict.R415.Recipes.Access.separatedTuples D).card : ℝ) * (A / t) ^ (↑D.candidates : ℕ)) := by
  intro P _ F _ p μ S hPF hp hMoment hAtom hμ D I hH hC hdiv hfine hsep hne o c A t hA ht hmean π
  exact Proofs.PilotCuts.candidateMaximum_comp_tail (I.Q F) D.candidates
    (fun j ω => RealizedAccess.objective hPF hp hMoment hμ D I o
      (c + Recipes.Access.markOffset D.markRadius j) ω) (Recipes.Access.withPhases I π)
    (Recipes.Access.separatedTuples D)
    (fun tup htup => hO018 hPF hp hMoment hAtom hμ D I hH hC hdiv hfine hsep o c tup htup π)
    hA ht (fun j => (hmean _ π).1) (fun j => (hmean _ π).2)

/-- Discharge the previously listed source lemmas. -/
theorem selected_cut_power_tail :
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
  (_hne : (AhlbergHoffman.Strict.R415.Recipes.Access.separatedTuples D).Nonempty) (o : Fin (2 : ℕ)) (c : ℤ × ℤ) (A t : ℝ)
  (_hA : (0 : ℝ) ≤ A) (_ht : (0 : ℝ) < t)
  (_hmean :
    ∀ (d : ℤ × ℤ) (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
      MeasureTheory.Integrable
          (fun (ω : I.Ω) =>
            (↑(AhlbergHoffman.Strict.R415.Closure.RealizedAccess.objective hPF hp hMoment hμ D I o d
                  (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)) :
              ℝ))
          (I.Q F) ∧
        ∫ (ω : I.Ω),
            (↑(AhlbergHoffman.Strict.R415.Closure.RealizedAccess.objective hPF hp hMoment hμ D I o d
                  (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)) :
              ℝ) ∂I.Q F ≤
          A)
  (π : AhlbergHoffman.Strict.R415.WorldKey × ℤ × ℤ → Fin (↑I.plan.phaseSize : ℕ)),
  (I.Q F : (a : Set I.Ω) → ENNReal)
      {ω : I.Ω |
        t <
          (↑(AhlbergHoffman.Strict.R415.Closure.RealizedAccess.markError hPF hp hMoment hμ D I o c
                (AhlbergHoffman.Strict.R415.Recipes.Access.withPhases I π ω)) :
            ℝ)} ≤
    ENNReal.ofReal
      ((↑(AhlbergHoffman.Strict.R415.Recipes.Access.separatedTuples D).card : ℝ) * (A / t) ^ (↑D.candidates : ℕ)) :=
  selected_cut_power_tail_obligation @AhlbergHoffman.Strict.R415.Closure.independent_cut_candidates

end AhlbergHoffman.Strict.R415.Closure
