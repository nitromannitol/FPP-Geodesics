/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Defects

/-! # Bounded signed intervals on completed-world copies of the input rules

The period envelope is
chosen before the two occurrence parameters. Thus these estimates also
apply to parameters selected using other roads and the whole world.
No independence of a selected interval and its defect envelope is used.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison

open AhlbergHoffman.Strict.R415.Integrator Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

def direction (I : Run P p S) : Fin 2 → Plane :=
  Fin.cases (directionA I.plan.g) (fun _ => directionB I.plan.g)

/-- Both original rules, with their actual common private field. -/
def inputRoad (I : Run P p S) (o : Fin 2) :
    AdmissibleRoad P I.n I.plan.g.frame (direction I o) ((I.plan.g.s : ℝ) / 1000) I.U :=
  Fin.cases I.roads.2.1 (fun _ => I.roads.2.2) o

theorem integral_inputRoad_signedPeriod_le (I : Run P p S) (o : Fin 2) :
    letI := I.U.sampleMeasurable
    (∫ q, signedPeriod I.f.h (inputRoad I o) q 0
      ∂P.prod (Measure.infinitePi I.U.law)) ≤ I.β := by
  let := I.U.sampleMeasurable
  simp only [signedPeriod, roadCut, Int.cast_zero, zero_add, Run.β, P10.pairMean]
  fin_cases o
  · exact le_max_left _ _
  · exact le_max_right _ _

variable (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- A finite, nonnegative defect envelope on the one world. -/
def periodEnvelope (I : Run P p S) (o : Fin 2) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (z : ℤ × ℤ) (a b : ℤ) (ω : I.Ω) : ℝ :=
  ∑ k ∈ Finset.Icc a b, worldPeriodDefect I (inputRoad I o)
    (Gauges.calibration hPF hp hMoment hμ I.f) (Gauges.retained I w) w r z k ω

theorem integrable_periodEnvelope (I : Run P p S) (o : Fin 2) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (z : ℤ × ℤ) (a b : ℤ) :
    Integrable (periodEnvelope hPF hp hMoment hμ I o w r z a b) (I.Q F) := by
  apply integrable_finsetSum
  intro k _
  exact integrable_worldPeriodDefect hPF I (inputRoad I o)
    (Gauges.calibration_spec hPF hp hMoment hμ I.f) _ w r z k

/-- The number of marked periods, rather than the chosen endpoints, controls the mean. -/
theorem integral_periodEnvelope_le (I : Run P p S) (o : Fin 2) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (z : ℤ × ℤ) (a b : ℤ) :
    (∫ ω, periodEnvelope hPF hp hMoment hμ I o w r z a b ω ∂I.Q F) ≤
      ((Finset.Icc a b).card : ℝ) * I.β := by
  unfold periodEnvelope
  rw [integral_finsetSum _ (fun k _ => integrable_worldPeriodDefect hPF I (inputRoad I o)
    (Gauges.calibration_spec hPF hp hMoment hμ I.f) _ w r z k)]
  calc
    _ ≤ ∑ _k ∈ Finset.Icc a b, I.β := by
      apply Finset.sum_le_sum
      intro k _
      rw [integral_worldPeriodDefect hPF I (inputRoad I o)
        (Gauges.calibration_spec hPF hp hMoment hμ I.f)]
      exact integral_inputRoad_signedPeriod_le I o
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The sum of complete marked defects telescopes even when the road has pauses. -/
theorem periodEnvelope_eq (I : Run P p S) (o : Fin 2) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (z : ℤ × ℤ)
    {a b : ℤ} (hab : a ≤ b) (ω : I.Ω) :
    let B := Gauges.calibration hPF hp hMoment hμ I.f
    let env := Gauges.environment I w ω
    let R := World.road (inputRoad I o) (Gauges.retained I w) w r z ω
    periodEnvelope hPF hp hMoment hμ I o w r z a b ω =
      defectPrimitive B env R (cutParameter R (b + 1 : ℤ)) -
        defectPrimitive B env R (cutParameter R a) := by
  intro B env R
  have he (k : ℤ) : worldPeriodDefect I (inputRoad I o) B (Gauges.retained I w) w r z k ω =
      defectPrimitive B env R (cutParameter R (k + 1 : ℤ)) -
        defectPrimitive B env R (cutParameter R k) := by
    change intervalDefect B env R (cutParameter R k) (cutParameter R ((k : ℝ) + 1)) = _
    simp only [Int.cast_add, Int.cast_one]
    exact intervalDefect_eq_primitive B env R (monotone_cutParameter R (by linarith))
  change (∑ k ∈ Finset.Icc a b,
    worldPeriodDefect I (inputRoad I o) B (Gauges.retained I w) w r z k ω) = _
  simp_rw [he]
  exact sum_Icc_telescope (fun k : ℤ => defectPrimitive B env R (cutParameter R k)) hab

/-- Signed raw cost: reversing an interval negates its bookkeeping value. -/
def signedCost (h : Plane →L[ℝ] ℝ) (env : Config) (R : ParametrizedWalk) (u v : ℝ) : ℝ :=
  interpolateSequence (costPrimitive env R) v - interpolateSequence (costPrimitive env R) u -
    h (walkPoint R v - walkPoint R u)

/-- Pathwise error for either orientation, bounded by one predetermined period envelope. -/
theorem ae_signedCost_error_le (I : Run P p S) (o : Fin 2) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (z : ℤ × ℤ) {a b : ℤ} (hab : a ≤ b) :
    ∀ᵐ ω ∂I.Q F, ∀ u v : ℝ,
      let R := World.road (inputRoad I o) (Gauges.retained I w) w r z ω
      cutParameter R a ≤ u → u ≤ cutParameter R (b + 1 : ℤ) →
      cutParameter R a ≤ v → v ≤ cutParameter R (b + 1 : ℤ) →
      |signedCost I.f.h (Gauges.environment I w ω) R u v -
        (occurrencePotential (Gauges.calibration hPF hp hMoment hμ I.f)
          (Gauges.environment I w ω) R v - I.f.h (walkPoint R v)) +
        (occurrencePotential (Gauges.calibration hPF hp hMoment hμ I.f)
          (Gauges.environment I w ω) R u - I.f.h (walkPoint R u))| ≤
        periodEnvelope hPF hp hMoment hμ I o w r z a b ω := by
  have hm := Recipes.Integrator.measurePreserving_environment hPF I w
  filter_upwards [hm.quasiMeasurePreserving.ae
    (Gauges.calibration_spec hPF hp hMoment hμ I.f).ae_edge_domination] with ω hω
  intro u v R hu hu' hv hv'
  let B := Gauges.calibration hPF hp hMoment hμ I.f
  let env := Gauges.environment I w ω
  have hmono : Monotone (defectPrimitive B env R) := monotone_defectPrimitive
    (fun k => (le_abs_self _).trans (hω _ _ (R.2.1 k)))
  have he : signedCost I.f.h env R u v -
      (occurrencePotential B env R v - I.f.h (walkPoint R v)) +
      (occurrencePotential B env R u - I.f.h (walkPoint R u)) =
      defectPrimitive B env R v - defectPrimitive B env R u := by
    simp only [signedCost, defectPrimitive, interpolateSequence_sub_sequence,
      occurrencePotential, map_sub]
    ring
  rw [he, periodEnvelope_eq hPF hp hMoment hμ I o w r z hab]
  exact abs_sub_le_iff.mpr ⟨sub_le_sub (hmono hv') (hmono hu),
    sub_le_sub (hmono hu') (hmono hv)⟩

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison
