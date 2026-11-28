/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Intervals
import Mathlib.MeasureTheory.Function.Floor

/-! # Selected signed interval estimates on the actual common world

These are estimates
for completed-world copies of the two input rules. They do not construct
the all-label local comparison required by `LocalComparisonInputs`.
In particular no assumption about selected paths is put into a numeric Side.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison

open AhlbergHoffman.Strict.R415.Integrator Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

theorem measurable_costPrimitive (I : Run P p S) (e : I.Ω → Config) (he : Measurable e)
    (R : I.Ω → ParametrizedWalk) (hR : Measurable (fun ω => (R ω).1)) (k : ℤ) :
    Measurable (fun ω => costPrimitive (e ω) (R ω) k) := by
  have hw (j : ℤ) : Measurable (fun ω =>
      (e ω ⟨s((R ω).1.1 j, (R ω).1.1 (j + 1)), (R ω).2.1 j⟩ : ℝ)) := by
    have hh := Recipes.Integrator.measurable_diagonal
      (fun xy : (ℤ × ℤ) × (ℤ × ℤ) => fun ω => (e ω (R413.toEdge xy.1 xy.2) : ℝ))
      (fun xy => NNReal.continuous_coe.measurable.comp ((measurable_pi_apply _).comp he))
      (fun ω => ((R ω).1.1 j, (R ω).1.1 (j + 1)))
      ((measurable_walkVertex hR measurable_const).prodMk
        (measurable_walkVertex hR measurable_const))
    convert hh using 1
    funext ω
    rw [R413.toEdge_dart ((R ω).2.1 j)]
  unfold costPrimitive integerPrimitive
  split
  · exact Finset.measurable_sum _ (fun j _ => hw j)
  · exact (Finset.measurable_sum _ (fun j _ => hw j)).neg

theorem measurable_interpolate_costPrimitive (I : Run P p S)
    (e : I.Ω → Config) (he : Measurable e)
    (R : I.Ω → ParametrizedWalk) (hR : Measurable (fun ω => (R ω).1))
    (u : I.Ω → ℝ) (hu : Measurable u) :
    Measurable (fun ω => interpolateSequence (costPrimitive (e ω) (R ω)) (u ω)) := by
  have hi := Int.measurable_floor.comp hu
  have hθ := hu.sub ((measurable_of_countable (fun k : ℤ => (k : ℝ))).comp hi)
  have h0 := Recipes.Integrator.measurable_diagonal
    (fun k ω => costPrimitive (e ω) (R ω) k)
    (measurable_costPrimitive I e he R hR) (fun ω => ⌊u ω⌋) hi
  have h1 := Recipes.Integrator.measurable_diagonal
    (fun k ω => costPrimitive (e ω) (R ω) k)
    (measurable_costPrimitive I e he R hR) (fun ω => ⌊u ω⌋ + 1) (hi.add_const 1)
  exact ((measurable_const.sub hθ).mul h0).add (hθ.mul h1)

variable (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem inputWorld_self (I : Run P p S) (r : RoadCopy I.periods I.plan.phaseSize) :
    Gauges.inputWorld I r.1.1 r = r.1.1 := by
  simp only [Gauges.inputWorld, ite_self]

/-- The fixed-phase specialization is the recipe itself, with the recipe's
private copy and phase displacement. -/
theorem roadAtPhase_self (I : Run P p S)
    (r : RoadCopy I.periods I.plan.phaseSize) (a : Fin (I.plan.phaseSize : ℕ)) :
    Gauges.roadAtPhase I r.1.1 r a =
      World.road (inputRoad I (Gauges.copyOrientation I r))
        (Gauges.retained I r.1.1) r.1.1
        (Gauges.seedCopy I r (Gauges.nominalOrigin I r +
          Gauges.offsetVector I (I.periods (Gauges.copyOrientation I r)) a))
        (Gauges.nominalOrigin I r +
          Gauges.offsetVector I (I.periods (Gauges.copyOrientation I r)) a) := by
  rcases r with ⟨t, q | q⟩ <;>
    simp only [Gauges.roadAtPhase, Gauges.inputWorld, ite_self]
  all_goals rfl

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison
