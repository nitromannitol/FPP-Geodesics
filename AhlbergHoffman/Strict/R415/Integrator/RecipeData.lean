/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Integrator.OwnerSides
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.Assembly
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkBounds
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.WorldKeys
public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Assembly
public import AhlbergHoffman.Strict.R415.Integrator.Templates
public import AhlbergHoffman.Strict.R415.Recipes.Output.OnWorld

/-! # One field record from the actual recipes

This is witness data, not existence: access still supplies its tunnel
and cut fields, and extraction its event setup. The output uses the total physical
recipe. Given those data, every field is assigned its named
recipe. There is no arbitrary field factory left to align at the collector.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Integrator

open Recipes

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The actual slot-indexed minimum, before forming a complete Fields record. -/
def recipeZ (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) : ℝ :=
  min (Primary.baseline I (Gauges.gauge hPF hp hMoment hμ I) o i ω)
    (Links.X hPF hp hMoment hμ I (Links.primaryLink I o) i ω / I.β +
      Primary.error I (Gauges.gauge hPF hp hMoment hμ I) o i ω)

/-- The signed spare period used by the charge recipe. The primary owner's
spare cost is its absolute value, not a different physical cost. -/
def recipeSpare (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) : ℝ :=
  P2.correctedPeriod I.f.h (World.environment (Primary.spareTube I o) Primary.spareBaselineWorld ω)
    (Primary.spareRoad I o ω) (fun k => Primary.spareGauge I (Gauges.gauge hPF hp hMoment hμ I) o k ω) i / I.β

/-- Normalized full row family, on the same space as its cap consumer. -/
def recipeRows (I : Run P p S) (a : Fin (I.plan.links : ℕ)) (j : ℕ) (k : ℤ) : I.Ω → ℝ :=
  fun ω => Links.rowValue hPF hp hMoment hμ I
    (Gauges.worldKey WorldKind.primary (Links.templateOrientation I a) 0) j k ω / I.β

omit hPF hp hMoment hμ in
/-- Event setup to be supplied by extraction's ordered choices. The scalar
choices and event definitions remain data, not assertions of H4. -/
structure ExtractionData (I : Run P p S) where
  metric : Set Config
  cut : Set I.Ω
  columns : Fin (I.plan.links : ℕ) → ℕ
  δ : ℝ
  η : ℝ
  ε : ℝ
  d : ℝ

def recipeGood (I : Run P p S) (E : ExtractionData I) : Set I.Ω :=
  Extraction.goodSet World.weights P E.metric E.cut
    (Extraction.rowBadSetAt (I.Q F) I.plan.M₀ I.plan.J (recipeRows hPF hp hMoment hμ I)
      E.columns E.δ E.η E.ε E.d)

/-- The remaining proof-witness data: access fields and extraction setup.
The output road is the total named recipe, not a field here. -/
structure RecipeData (I : Run P p S) (κ : Access.AccessConstants) (R : ℕ) (hR : 64 ≤ R) where
  tunnels : Access.Site → Fin κ.τ → I.Ω → ℝ≥0
  cutError : Access.Site → I.Ω → ℝ≥0
  extraction : ExtractionData I

/-- Assign all fields from the actual named recipes, using the plan's ONE
thin shape. The independent claims about these data occur in OwnerInputs. -/
def recipeFields (I : Run P p S) {κ : Access.AccessConstants} {R : ℕ} {hR : 64 ≤ R}
    (D : RecipeData I κ R hR) : Fields I where
  registration := Gauges.registration I
  potential := Gauges.potential hPF hp hMoment hμ I
  reference := Gauges.reference I
  cell := Gauges.cell I
  X := Links.X hPF hp hMoment hμ I
  primaryLink := Links.primaryLink I
  baseline := Primary.baseline I (Gauges.gauge hPF hp hMoment hμ I)
  error := Primary.error I (Gauges.gauge hPF hp hMoment hμ I)
  tail := Access.tailOf I.plan.thinShape I D.tunnels D.cutError
  good := recipeGood hPF hp hMoment hμ I D.extraction
  transition := Primary.transition I (Gauges.gauge hPF hp hMoment hμ I)
  charge := Output.charge I R (recipeZ hPF hp hMoment hμ I)
    (Primary.transition I (Gauges.gauge hPF hp hMoment hμ I)) (recipeSpare hPF hp hMoment hμ I)
  output := Output.outputOnWorld I R hR (recipeZ hPF hp hMoment hμ I)
    (Primary.transition I (Gauges.gauge hPF hp hMoment hμ I))

end AhlbergHoffman.Strict.R415.Integrator
