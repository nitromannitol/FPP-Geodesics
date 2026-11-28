/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.Integrability
public import AhlbergHoffman.Strict.Roads.PeriodStationarity
public import AhlbergHoffman.Strict.Roads.CostReindex

/-! # Period defects on the common world

The physical interval and its calibration use the same completed
environment. All newly defined random functions have domain `I.Ω`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

open AhlbergHoffman.Strict.R415.Integrator Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- The actual calibration defect of a marked period of a translated rule. -/
def worldPeriodDefect (I : Run P p S)
    {v : Plane} {radius : ℝ}
    (R : AdmissibleRoad P I.n I.plan.g.frame v radius I.U)
    (B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ)
    (T : Set Edge) (w : WorldKey) (r : RoadCopy I.periods I.plan.phaseSize)
    (z : ℤ × ℤ) (k : ℤ) (ω : I.Ω) : ℝ :=
  intervalDefect B (World.environment T w ω) (World.road R T w r z ω)
    (cutParameter (World.road R T w r z ω) k)
    (cutParameter (World.road R T w r z ω) (k + 1))

/-- Translate the calibration and weights together, before using the input marginal. -/
theorem ae_worldPeriodDefect_eq (hPF : IsIIDWeights P F) (I : Run P p S)
    {v : Plane} {radius : ℝ}
    (R : AdmissibleRoad P I.n I.plan.g.frame v radius I.U)
    {h : Plane →L[ℝ] ℝ} {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ}
    (hB : Calibration.IsCalibration P h B)
    (T : Set Edge) (w : WorldKey) (r : RoadCopy I.periods I.plan.phaseSize)
    (z : ℤ × ℤ) (k : ℤ) :
    ∀ᵐ ω ∂I.Q F, worldPeriodDefect I R B T w r z k ω =
      periodDefect B R (World.input T w r z ω) k := by
  have hm : MeasurePreserving (World.environment (U := I.U)
      (d := I.periods) (m := I.plan.phaseSize) T w) (I.Q F) P :=
    ⟨World.measurable_environment T w,
      (World.map_environment F T w).trans (World.iid_eq_product hPF).symm⟩
  filter_upwards [hm.quasiMeasurePreserving.ae hB.identities] with ω hω
  let q := World.input (U := I.U) T w r z ω
  have hv (j : ℤ) : (World.road R T w r z ω).1.1 (j + 0) =
      (R.rule q).1.1 j + z := by
    simp only [World.road, P1.translateRoad, add_zero, q]
  have hk : (k : ℝ) ≤ (k + 1 : ℤ) := by exact_mod_cast (show k ≤ k + 1 by omega)
  have he := intervalDefect_reindex hω.1 hω.2.2 0 z hv
    (monotone_cutParameter (R.rule q) hk)
  simpa only [worldPeriodDefect, World.road, P1.cutParameter_translate,
    Int.cast_zero, add_zero, periodDefect_eq_intervalDefect, q,
    World.input, inputShift, Shape.shift_apply, Int.cast_add, Int.cast_one] using he

theorem integrable_worldPeriodDefect (hPF : IsIIDWeights P F) (I : Run P p S)
    {v : Plane} {radius : ℝ}
    (R : AdmissibleRoad P I.n I.plan.g.frame v radius I.U)
    {h : Plane →L[ℝ] ℝ} {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ}
    (hB : Calibration.IsCalibration P h B)
    (T : Set Edge) (w : WorldKey) (r : RoadCopy I.periods I.plan.phaseSize)
    (z : ℤ × ℤ) (k : ℤ) :
    Integrable (worldPeriodDefect I R B T w r z k) (I.Q F) := by
  let := I.U.sampleMeasurable
  have hm : MeasurePreserving (World.input (U := I.U) T w r z) (I.Q F)
      (P.prod (Measure.infinitePi I.U.law)) :=
    World.measurePreserving_translated_input (U := I.U) hPF T w r z
  exact (hm.integrable_comp_of_integrable (integrable_periodDefect hB R k)).congr
    ((ae_worldPeriodDefect_eq hPF I R hB T w r z k).mono fun _ hω => hω.symm)

/-- Every translated period has the original rule's period-zero defect mean. -/
theorem integral_worldPeriodDefect (hPF : IsIIDWeights P F) (I : Run P p S)
    {v : Plane} {radius : ℝ}
    (R : AdmissibleRoad P I.n I.plan.g.frame v radius I.U)
    {h : Plane →L[ℝ] ℝ} {B : Config → (ℤ × ℤ) → (ℤ × ℤ) → ℝ}
    (hB : Calibration.IsCalibration P h B)
    (T : Set Edge) (w : WorldKey) (r : RoadCopy I.periods I.plan.phaseSize)
    (z : ℤ × ℤ) (k : ℤ) :
    (∫ ω, worldPeriodDefect I R B T w r z k ω ∂I.Q F) =
      letI := I.U.sampleMeasurable
      ∫ q, signedPeriod h R q 0 ∂P.prod (Measure.infinitePi I.U.law) := by
  let := I.U.sampleMeasurable
  have hm : MeasurePreserving (World.input (U := I.U) T w r z) (I.Q F)
      (P.prod (Measure.infinitePi I.U.law)) :=
    World.measurePreserving_translated_input (U := I.U) hPF T w r z
  rw [integral_congr_ae (ae_worldPeriodDefect_eq hPF I R hB T w r z k)]
  have hi : AEStronglyMeasurable (fun q => periodDefect B R q k)
      ((I.Q F).map (World.input T w r z)) := by
    rw [hm.map_eq]
    exact (integrable_periodDefect hB R k).aestronglyMeasurable
  have he := integral_map (μ := I.Q F) hm.measurable.aemeasurable hi
  rw [hm.map_eq] at he
  exact he.symm.trans (integral_periodDefect_eq_zeroPeriod hPF hB R k)

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
