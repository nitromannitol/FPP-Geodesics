/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.PreservedMeans

/-! # Physical period means on the common world

Translating both the
weights and the rule preserves its actual signed physical cost.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison

open AhlbergHoffman.Strict.R415.Integrator Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

theorem roadPeriodCost_translate (env : Config) (R : ParametrizedWalk) (z : ℤ × ℤ) (k : ℤ) :
    roadPeriodCost env (P1.translateRoad R z) k = roadPeriodCost (Shape.shift z env) R k := by
  unfold roadPeriodCost
  simp only [P1.cutParameter_translate, Shape.shift_apply]
  rfl

def rawSignedPeriod (I : Run P p S) {d : Plane} {ρ : ℝ}
    (R : AdmissibleRoad P I.n I.plan.g.frame d ρ I.U)
    (T : Set Edge) (w : WorldKey) (r : RoadCopy I.periods I.plan.phaseSize)
    (z : ℤ × ℤ) (k : ℤ) (ω : I.Ω) : ℝ :=
  let W := World.road R T w r z ω
  roadPeriodCost (World.environment T w ω) W k -
    I.f.h (walkPoint W (cutParameter W (k + 1)) - walkPoint W (cutParameter W k))

theorem rawSignedPeriod_eq_input (I : Run P p S) {d : Plane} {ρ : ℝ}
    (R : AdmissibleRoad P I.n I.plan.g.frame d ρ I.U)
    (T : Set Edge) (w : WorldKey) (r : RoadCopy I.periods I.plan.phaseSize)
    (z : ℤ × ℤ) (k : ℤ) (ω : I.Ω) :
    rawSignedPeriod I R T w r z k ω = signedPeriod I.f.h R (World.input T w r z ω) k := by
  simp only [rawSignedPeriod, World.road, roadPeriodCost_translate, P1.cutParameter_translate,
    P1.walkPoint_translate, add_sub_add_right_eq_sub, signedPeriod, roadCut,
    World.input, inputShift]

theorem integrable_rawSignedPeriod (hPF : IsIIDWeights P F) (I : Run P p S)
    {d : Plane} {ρ : ℝ} (R : AdmissibleRoad P I.n I.plan.g.frame d ρ I.U)
    (T : Set Edge) (w : WorldKey) (r : RoadCopy I.periods I.plan.phaseSize)
    (z : ℤ × ℤ) (k : ℤ) :
    Integrable (rawSignedPeriod I R T w r z k) (I.Q F) := by
  let := I.U.sampleMeasurable
  have hm := World.measurePreserving_translated_input (U := I.U) hPF T w r z
  exact (hm.integrable_comp_of_integrable (integrable_signedPeriod I.f.h R k)).congr
    (ae_of_all _ (fun ω => (rawSignedPeriod_eq_input I R T w r z k ω).symm))

theorem integral_rawSignedPeriod (hPF : IsIIDWeights P F) (I : Run P p S)
    {d : Plane} {ρ : ℝ} (R : AdmissibleRoad P I.n I.plan.g.frame d ρ I.U)
    (T : Set Edge) (w : WorldKey) (r : RoadCopy I.periods I.plan.phaseSize)
    (z : ℤ × ℤ) (k : ℤ) :
    (∫ ω, rawSignedPeriod I R T w r z k ω ∂I.Q F) =
      letI := I.U.sampleMeasurable
      ∫ q, signedPeriod I.f.h R q 0 ∂P.prod (Measure.infinitePi I.U.law) := by
  let := I.U.sampleMeasurable
  have hm : MeasurePreserving (World.input (U := I.U) T w r z) (I.Q F)
      (P.prod (Measure.infinitePi I.U.law)) :=
    World.measurePreserving_translated_input (U := I.U) hPF T w r z
  simp_rw [rawSignedPeriod_eq_input]
  have hi : AEStronglyMeasurable (fun q => signedPeriod I.f.h R q k)
      ((I.Q F).map (World.input T w r z)) := by
    rw [hm.map_eq]
    exact (integrable_signedPeriod I.f.h R k).aestronglyMeasurable
  have he := integral_map (μ := I.Q F) hm.measurable.aemeasurable hi
  rw [hm.map_eq] at he
  exact he.symm.trans (integral_signedPeriod_eq_zeroPeriod hPF I.f.h R k)

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison
