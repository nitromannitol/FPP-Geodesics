/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Improvement.PhasedGauge

public import AhlbergHoffman.Strict.R415.Integrator.NumericChoices
public import AhlbergHoffman.Strict.R415.Integrator.Covariance
public import AhlbergHoffman.Strict.R415.Integrator.ColumnLocality
public import AhlbergHoffman.Strict.R415.Integrator.JointTranslation
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.NegativePart
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.Attainment
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.CorrectedPeriods
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.SlotEnvelope
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.RadiusComparison
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MeanSchedule
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.RecordWindows
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Main
public import AhlbergHoffman.Strict.R415.Recipes.Access.Collection.H3Routes
public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Plan
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks.Main

/-! # Imports of the closure definitions

No hypothesis bundle or new probability space is introduced here.
-/

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes

/-- The (A,B) frame, with the axes interchanged in orientation one. -/
def sourceFrame {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ}
    {μ : PlaneNorm} {S : Schedule μ} (I : Run P p S) (o : Fin 2) :
    Plane ≃L[ℝ] (Fin 2 → ℝ) :=
  Recipes.Integrator.PieceLinks.primaryFrame I o

end AhlbergHoffman.Strict.R415.Closure
