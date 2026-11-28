/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseAccess
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J8.O016
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Conditional form of `measurable_cut_event` (measurability of the cut event). -/
theorem measurable_cut_event_obligation
    (hO016 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.measurable_cut_objective) :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (D : AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign)
  (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S) (o : Fin (2 : ℕ)) (R : ℕ) (lam : ℝ),
  MeasurableSet (AhlbergHoffman.Strict.R415.Closure.sourceCutEvent hPF hp hMoment hμ D I o R lam) := by
  intro P _ F _ p μ S hPF hp hMoment hAtom hμ D I o R lam
  have hE : ∀ c, Measurable (RealizedAccess.markError hPF hp hMoment hμ D I o c) := fun c =>
    P4.measurable_candidateMaximum _ _ (fun j => hO016 hPF hp hMoment hAtom hμ D I o _) _
  have hset : sourceCutEvent hPF hp hMoment hμ D I o R lam =
      ⋂ c ∈ Recipes.Access.cellBox (0, 0) R, {ω : I.Ω |
        (RealizedAccess.markError hPF hp hMoment hμ D I o c ω : ℝ) ≤
          lam * (I.n : ℝ) / Recipes.Access.gaugeNorm D I} := by
    ext ω
    simp [sourceCutEvent]
  rw [hset]
  exact Finset.measurableSet_biInter _ fun c _ =>
    measurableSet_le (hE c).coe_nnreal_real measurable_const

/-- Discharge the previously listed source lemmas. -/
theorem measurable_cut_event :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (D : AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign)
  (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S) (o : Fin (2 : ℕ)) (R : ℕ) (lam : ℝ),
  MeasurableSet (AhlbergHoffman.Strict.R415.Closure.sourceCutEvent hPF hp hMoment hμ D I o R lam) :=
  measurable_cut_event_obligation @AhlbergHoffman.Strict.R415.Closure.measurable_cut_objective

end AhlbergHoffman.Strict.R415.Closure
