/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.PhaseIntervals
import Mathlib.Probability.Independence.Integration

/-! # Spatial observations and the independent phase coordinates

Fixed-phase defects use only spatial primitives.
All maps and integrals below remain on the run's one world.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison

open AhlbergHoffman.Strict.R415.Integrator Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

def spatialCoordinates (I : Run P p S) : Set I.Coord
  | .inl _ => True
  | .inr (.inl _) => True
  | .inr (.inr _) => False

@[instance_reducible] def spatialSigma (I : Run P p S) : MeasurableSpace I.Ω :=
  World.observation (spatialCoordinates I)

def spatialProjection (I : Run P p S) (ω : I.Ω) : I.Ω
  | .inl q => ω (.inl q)
  | .inr (.inl q) => ω (.inr (.inl q))
  | .inr (.inr _) => ⟨0, I.plan.phaseSize.pos⟩

theorem measurable_spatialProjection (I : Run P p S) :
    Measurable[spatialSigma I] (spatialProjection I) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (spatialProjection I)
    (⨆ i : I.Coord, MeasurableSpace.comap (fun ω : I.Ω => ω i) inferInstance) ≤ _
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, iSup_le_iff,
    ← measurable_iff_comap_le]
  intro i
  rcases i with q | q
  · exact World.measurable_coordinate trivial
  · rcases q with q | q
    · exact World.measurable_coordinate trivial
    · exact measurable_const

theorem environment_spatialProjection (I : Run P p S) (T : Set Edge)
    (w : WorldKey) (ω : I.Ω) :
    World.environment T w (spatialProjection I ω) = World.environment T w ω := by
  funext e
  unfold World.environment World.environmentCoordinate
  rfl

theorem input_spatialProjection (I : Run P p S) (T : Set Edge)
    (w : WorldKey) (r : RoadCopy I.periods I.plan.phaseSize) (z : ℤ × ℤ) (ω : I.Ω) :
    World.input T w r z (spatialProjection I ω) = World.input T w r z ω := by
  unfold World.input
  rw [environment_spatialProjection]
  rfl

theorem roadAtPhase_spatialProjection (I : Run P p S) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (a : Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) :
    Gauges.roadAtPhase I w r a (spatialProjection I ω) = Gauges.roadAtPhase I w r a ω := by
  rw [roadAtPhase_eq_raw]
  unfold World.road
  rw [input_spatialProjection]

theorem phasePeriodDefect_spatialProjection (I : Run P p S) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (a : Fin (I.plan.phaseSize : ℕ)) (k : ℤ) (ω : I.Ω) :
    phasePeriodDefect hPF hp hMoment hμ I w r a k (spatialProjection I ω) =
      phasePeriodDefect hPF hp hMoment hμ I w r a k ω := by
  unfold phasePeriodDefect Gauges.environment
  rw [environment_spatialProjection, roadAtPhase_spatialProjection]

theorem spatialMeasurable_phasePeriodDefect (I : Run P p S) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (a : Fin (I.plan.phaseSize : ℕ)) (k : ℤ) :
    Measurable[spatialSigma I] (phasePeriodDefect hPF hp hMoment hμ I w r a k) := by
  convert (measurable_phasePeriodDefect hPF hp hMoment hμ I w r a k).comp
    (measurable_spatialProjection I) using 1
  funext ω
  exact (phasePeriodDefect_spatialProjection hPF hp hMoment hμ I w r a k ω).symm

theorem spatialMeasurable_phaseEnvelope (I : Run P p S) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (a : Fin (I.plan.phaseSize : ℕ)) (i j : ℤ) :
    Measurable[spatialSigma I] (phaseEnvelope hPF hp hMoment hμ I w r a i j) :=
  Finset.measurable_sum _ (fun k _ =>
    spatialMeasurable_phasePeriodDefect hPF hp hMoment hμ I w r a k)

theorem indep_spatial_phase (I : Run P p S) :
    Indep (spatialSigma I) (Fields.phaseSigma (I := I)) (I.Q F) := by
  apply World.indep_of_disjoint
  apply Set.disjoint_left.mpr
  rintro i hi ⟨w, x, rfl⟩
  exact hi

theorem integral_phaseIndicator_mul (I : Run P p S) {A : Set I.Ω}
    (hA : MeasurableSet[Fields.phaseSigma (I := I)] A) {f : I.Ω → ℝ}
    (hf : Measurable[spatialSigma I] f) :
    (∫ ω, A.indicator f ω ∂I.Q F) =
      (I.Q F A).toReal * ∫ ω, f ω ∂I.Q F := by
  have hAi : Measurable[Fields.phaseSigma (I := I)] (A.indicator (fun _ : I.Ω => (1 : ℝ))) :=
    measurable_const.indicator hA
  have hi : IndepFun (A.indicator (fun _ : I.Ω => (1 : ℝ))) f (I.Q F) :=
    (IndepFun_iff_Indep _ _ _).mpr
      (indep_of_indep_of_le (indep_spatial_phase (F := F) I).symm hAi.comap_le hf.comap_le)
  have hAg : MeasurableSet A := (Recipes.Integrator.observation_le I _) _ hA
  have hmAi := hAi.mono (Recipes.Integrator.observation_le I _) le_rfl
  have hmf := hf.mono (Recipes.Integrator.observation_le I _) le_rfl
  have he := hi.integral_fun_mul_eq_mul_integral hmAi.aestronglyMeasurable hmf.aestronglyMeasurable
  have hfun : (fun ω => A.indicator (fun _ : I.Ω => (1 : ℝ)) ω * f ω) = A.indicator f := by
    funext ω
    by_cases hω : ω ∈ A <;> simp [hω]
  rw [hfun, integral_indicator_const 1 hAg] at he
  simpa only [smul_eq_mul, mul_one, Measure.real] using he

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison
