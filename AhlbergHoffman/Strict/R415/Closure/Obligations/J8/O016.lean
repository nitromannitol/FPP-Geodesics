/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.BaseAccess
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O007
public import AhlbergHoffman.Strict.R415.Closure.Obligations.J3.O008
public import AhlbergHoffman.Strict.R415.Closure.Tools.StatementType

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure

/-- Conditional form of `measurable_cut_objective` (measurability of the cut objective). -/
theorem measurable_cut_objective_obligation
    (hO007 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.measurable_access_envelope)
    (hO008 : closure_statement% @AhlbergHoffman.Strict.R415.Closure.measurable_gauge_envelope) :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (D : AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign)
  (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S) (o : Fin (2 : ℕ)) (c : ℤ × ℤ),
  Measurable (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.objective hPF hp hMoment hμ D I o c) := by
  intro P _ F _ p μ S hPF hp hMoment hAtom hμ D I o c
  have hU : Measurable (RealizedAccess.localU hPF hp hMoment hμ D I o c) :=
    Recipes.Access.measurable_spatialKernel _ _ (hO007 hPF hp hMoment hAtom hμ D I o c)
  have hV : Measurable (RealizedAccess.localV hPF hp hMoment hμ D I o c) :=
    Recipes.Access.measurable_spatialKernel _ _ (hO008 hPF hp hMoment hAtom hμ D I o c)
  unfold RealizedAccess.objective Recipes.Access.jointObjective
  exact ((Recipes.Access.measurable_cellEnvelope _ _ _ _ hU).div_const _).add
    (hV.ennreal_toNNReal.div_const _)

/-- Discharge the previously listed source lemmas. -/
theorem measurable_cut_objective :
    ∀ {P : MeasureTheory.Measure AhlbergHoffman.Config} [MeasureTheory.IsProbabilityMeasure P]
  {F : MeasureTheory.Measure NNReal} [MeasureTheory.IsProbabilityMeasure F] {p : ℝ}
  {μ : AhlbergHoffman.PlaneNorm} {S : AhlbergHoffman.Strict.R415.Integrator.Schedule μ}
  (hPF : AhlbergHoffman.IsIIDWeights P F) (hp : (1 : ℝ) < p) (hMoment : ∫⁻ (t : NNReal), (↑t : ENNReal) ^ p ∂F < ⊤)
  (_hAtom : (F : (a : Set NNReal) → ENNReal) {AhlbergHoffman.Strict.weightEssInf F} < (1 / 2 : ENNReal))
  (hμ : AhlbergHoffman.IsShapeNorm P μ) (D : AhlbergHoffman.Strict.R415.Recipes.Access.AccessDesign)
  (I : AhlbergHoffman.Strict.R415.Integrator.Run P p S) (o : Fin (2 : ℕ)) (c : ℤ × ℤ),
  Measurable (AhlbergHoffman.Strict.R415.Closure.RealizedAccess.objective hPF hp hMoment hμ D I o c) :=
  measurable_cut_objective_obligation @AhlbergHoffman.Strict.R415.Closure.measurable_access_envelope @AhlbergHoffman.Strict.R415.Closure.measurable_gauge_envelope

end AhlbergHoffman.Strict.R415.Closure
