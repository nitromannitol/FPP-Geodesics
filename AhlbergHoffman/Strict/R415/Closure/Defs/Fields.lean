/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.SelectedCuts

@[expose] public noncomputable section
open MeasureTheory Set Finset
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes Recipes.Access Extraction
variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

variable {t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants}

/-- Actual per-orientation numeric fine choices. -/
abbrev fineAt (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) (o : Fin 2) :=
  (orderedData hPF hp hMoment hμ).fine I.f I.request o

/-- Actual per-orientation diagrams. -/
abbrev shapeAt (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) (o : Fin 2) :=
  (orderedData hPF hp hMoment hμ).shape I.f I.request o

/-- The weak-law candidate count, fixed before the menu. -/
abbrev candidatesAt (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) :=
  (orderedData hPF hp hMoment hμ).candidates I.f I.request

/-- The actual finite family in the template's own frame and environment. -/
def designAt (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) (o : Fin 2) : AccessDesign :=
  sourceDesign p I.plan.g o I.plan.H (candidatesAt hPF hp hMoment hμ I)

/-- Each column count uses its own target in the (A,B) frame: `sourceColumns`, the
count of the record `phasedRecordAt` and of the numeric witness. The column count
in the plan frame is a different, smaller count. -/
def columnsAt (I : Run P p (sourceSchedule hPF hp hMoment hμ t))
    (a : Fin (I.plan.links : ℕ)) : ℕ :=
  sourceColumns I.plan (Links.templateOrientation I a) I.n

/-- The raw common full-measure event: physical input tracking, the same
calibration in every template environment, and agreement of the explicit
local representatives with their physical formulas. -/
def regularRaw (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) : Set I.Ω :=
  {ω | (∀ o l u,
    ‖I.plan.g.frame ((1/(I.n : ℝ)) •
      (walkPoint (RealizedAccess.road I o l ω) u-
        toPlane (Gauges.displacement I (RealizedAccess.copy I o l) ω)) -
      (RealizedAccess.road I o l ω).1.2 u • Recipes.Output.outputDirection I.plan.g
        (if l.family = 0 then o else Gauges.transverse o))‖ ≤ (I.plan.g.s : ℝ)/1000) ∧
    (∀ o (x y z : ℤ × ℤ),
      Gauges.calibration hPF hp hMoment hμ I.f (RealizedAccess.environment I o ω) x z =
        Gauges.calibration hPF hp hMoment hμ I.f (RealizedAccess.environment I o ω) x y +
        Gauges.calibration hPF hp hMoment hμ I.f (RealizedAccess.environment I o ω) y z) ∧
    (∀ o (x y : ℤ × ℤ) (γ : grid.Walk x y),
      Gauges.calibration hPF hp hMoment hμ I.f (RealizedAccess.environment I o ω) x y ≤
        (walkCost (RealizedAccess.environment I o ω) γ : ℝ)) ∧
    (∀ o c, RealizedAccess.localU hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o c ω =
      RealizedAccess.accessEnvelope hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o c ω) ∧
    (∀ o c, RealizedAccess.localV hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o c ω =
      RealizedAccess.gaugeEnvelope hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o c ω) ∧
    (∀ o z t, RealizedAccess.reward hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o z t ω =
      RealizedAccess.rawReward hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o z t ω)}

/-- Measurable common full-measure restriction; its probability-one clause
is a separate statement. -/
def regular (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) : Set I.Ω :=
  (toMeasurable (I.Q F) (regularRaw hPF hp hMoment hμ I)ᶜ)ᶜ

/-- Each template's weak-law metric event toward its own endpoint. -/
def metricAt (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) (o : Fin 2) : Set Config :=
  extractionMetricEventAt P F μ p (orientEnd I.f o) I.plan.lengthPower I.n
    (fineAt hPF hp hMoment hμ I o).C₀

/-- The common cut event includes both orientations' metric events and
both cut-gauge events. -/
def cutAt (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) : Set I.Ω :=
  (regular hPF hp hMoment hμ I ∩ ⋂ o : Fin 2,
    sourceCutEvent hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o
      ((I.n : ℕ)^(I.plan.lengthPower+5))
      (fineAt hPF hp hMoment hμ I o).lam) ∩
    ⋂ a, templateEnv I a ⁻¹' (toMeasurable P (metricAt hPF hp hMoment hμ I
      (Links.templateOrientation I a))ᶜ)ᶜ

/-- Membership in the common cut event retains the physical regular event. -/
theorem regular_of_cut (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) {ω : I.Ω}
    (hω : ω ∈ cutAt hPF hp hMoment hμ I) : ω ∈ regular hPF hp hMoment hμ I := hω.1.1

/-- The simultaneous row event uses the actual normalized link columns.
 The numeric witness supplies shared tolerances. -/
def rowBadAt (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) : Set I.Ω :=
  let ch := fineAt hPF hp hMoment hμ I 0
  rowBadSetAt (I.Q F) I.plan.M₀ I.plan.J (Improvement.phasedRecipeRows hPF hp hMoment hμ I)
    (columnsAt hPF hp hMoment hμ I) ch.δ ch.η ch.ε 2

/-- All metric restrictions are in cutAt in their own environments. The
outer metric event in the generic collector is univ. -/
def goodAt (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) : Set I.Ω :=
  goodSet World.weights P Set.univ (cutAt hPF hp hMoment hμ I) (rowBadAt hPF hp hMoment hμ I)

/-- The structural cluster radius. -/
def radiusAt (f : FlatFace μ) : ℕ := max 64 ((orderedData hPF hp hMoment hμ).radius f)

/-- The actual aligned field record, with the two-diagram access and
extraction fields in the (A,B) frame. Costs are localized; X and the rows use the
phased family, a.e. equal to the localized link family. -/
def fieldsAt (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) : Fields I where
  registration := Gauges.registration I
  potential := Gauges.potential hPF hp hMoment hμ I
  reference := Gauges.reference I
  cell := Gauges.cell I
  X := Improvement.phasedX hPF hp hMoment hμ I
  primaryLink := Links.primaryLink I
  baseline := Improvement.localBaseline hPF hp hMoment hμ I
  error := Improvement.localError hPF hp hMoment hμ I
  transition := Improvement.localTransition hPF hp hMoment hμ I
  tail := RealizedAccess.tail hPF hp hMoment hμ (designAt hPF hp hMoment hμ I)
    (shapeAt hPF hp hMoment hμ I) I
  good := goodAt hPF hp hMoment hμ I
  charge := Output.localCharge hPF hp hMoment hμ (radiusAt hPF hp hMoment hμ I.f) I
  output := Output.localOutput hPF hp hMoment hμ (radiusAt hPF hp hMoment hμ I.f)
    (le_max_left _ _) I

/-- One actual construction on one schedule. -/
def construction (t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants) :
    Construction P p μ :=
  ⟨sourceSchedule hPF hp hMoment hμ t, fieldsAt hPF hp hMoment hμ⟩

end AhlbergHoffman.Strict.R415.Closure
