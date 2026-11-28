/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.AnchorRecords
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Observed

/-! # Fixed-phase versions of the anchors and their local attachments -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison

open AhlbergHoffman.Strict.R415.Integrator Roads Deterministic.Slots

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

def phaseAnchorParameter (I : Run P p S) (l : I.Λ)
    (b : Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) : ℝ :=
  let R := Gauges.roadAtPhase I (labelWorld l) l.2.1 b ω
  let c := cutParameter R (l.2.2.1 : ℝ)
  max c (min ((⌊c⌋+Gauges.occurrenceOffset l.2.2.2 : ℤ) : ℝ)
    (cutParameter R ((l.2.2.1 : ℝ)+1)))

def phasePotential (hPF : IsIIDWeights P F) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
    (I : Run P p S) (l : I.Λ) (b : Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) : ℝ :=
  let R := Gauges.roadAtPhase I (labelWorld l) l.2.1 b ω
  occurrencePotential (Gauges.calibration hPF hp hMoment hμ I.f)
    (Gauges.environment I (labelWorld l) ω) R (phaseAnchorParameter I l b ω) -
    I.f.h (walkPoint R (phaseAnchorParameter I l b ω))

theorem potential_eq_phasePotential (hPF : IsIIDWeights P F) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
    (I : Run P p S) (l : I.Λ) (ω : I.Ω) :
    Gauges.potential hPF hp hMoment hμ I l ω =
      phasePotential hPF hp hMoment hμ I l (Gauges.phase I l.2.1 ω) ω := by
  unfold Gauges.potential Gauges.anchor
  rw [graphPotential_walkPointGraph]
  rfl

theorem phaseAnchor_clock_bounds (I : Run P p S) (l : I.Λ)
    (b : Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) :
    let R := Gauges.roadAtPhase I (labelWorld l) l.2.1 b ω
    R.1.2 (phaseAnchorParameter I l b ω) ∈ Icc (l.2.2.1 : ℝ) ((l.2.2.1 : ℝ)+1) := by
  intro R
  have hmono : cutParameter R (l.2.2.1 : ℝ) ≤ cutParameter R ((l.2.2.1 : ℝ)+1) :=
    monotone_cutParameter R (by linarith)
  have hlo : cutParameter R (l.2.2.1 : ℝ) ≤ phaseAnchorParameter I l b ω := le_max_left _ _
  have hhi : phaseAnchorParameter I l b ω ≤ cutParameter R ((l.2.2.1 : ℝ)+1) :=
    max_le hmono (min_le_right _ _)
  exact ⟨by simpa only [P1.clock_cutParameter] using P1.clock_monotone R hlo,
    by simpa only [P1.clock_cutParameter] using P1.clock_monotone R hhi⟩

def anchorComparison (I : Run P p S) (l : I.Λ) (a : Fin (I.plan.phaseSize : ℕ))
    (H : ℕ) (l' : I.Λ) (b : Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) : ℝ :=
  let R := Gauges.roadAtPhase I (labelWorld l') l'.2.1 b ω
  let k : ℝ := l'.2.2.1
  recordAnchorCost I.f.h (observedEnvironment I l a H ω)
    (roadRecord R k (k+2) (by linarith)).2
    (roadRecord R (k+1) (k+2) (by linarith)).2 (Gauges.occurrenceOffset l'.2.2.2)

theorem measurable_anchorComparison (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (l l' : I.Λ)
    (hw : labelWorld l = labelWorld l')
    (a : Fin (I.plan.phaseSize : ℕ))
    (hz : |(Gauges.registration I a l).1 - (Gauges.registration I a l').1| +
      |(Gauges.registration I a l).2 - (Gauges.registration I a l').2| ≤ 1)
    (b : Fin (I.plan.phaseSize : ℕ)) (H : ℕ) (hH : 64 ≤ H)
    (hscale : ‖(networkFrame I.plan.g).toContinuousLinearMap‖ ≤ (I.n : ℝ)) :
    Measurable[World.observation (localSpatial I (labelWorld l) a H (Gauges.registration I a l))]
      (anchorComparison I l a H l' b) := by
  let : MeasurableSpace I.Ω :=
    World.observation (localSpatial I (labelWorld l) a H (Gauges.registration I a l))
  unfold anchorComparison
  apply measurable_recordAnchorCost I.f.h _ (measurable_observedEnvironment I l a H)
  · exact phaseRecord_local I hdiv l l' hw a hz b H hH hscale _ _ (by linarith) (by linarith) (by linarith)
  · exact phaseRecord_local I hdiv l l' hw a hz b H hH hscale _ _ (by linarith) (by linarith) (by linarith)

theorem anchorComparison_eq (I : Run P p S) (l l' : I.Λ)
    (a b : Fin (I.plan.phaseSize : ℕ))
    (H : ℕ) (hH : 64 ≤ H)
    (hscale : ‖(networkFrame I.plan.g).toContinuousLinearMap‖ ≤ (I.n : ℝ)) (ω : I.Ω)
    (hR : TracksAt I (Gauges.nominalPoint I l) (Gauges.copyOrientation I l'.2.1) l'.2.2.1
      (Gauges.roadAtPhase I (labelWorld l') l'.2.1 b ω) 4) :
    anchorComparison I l a H l' b ω =
      signedCost I.f.h (Gauges.environment I (labelWorld l) ω)
        (Gauges.roadAtPhase I (labelWorld l') l'.2.1 b ω)
        (cutParameter (Gauges.roadAtPhase I (labelWorld l') l'.2.1 b ω) (l'.2.2.1 : ℝ))
        (phaseAnchorParameter I l' b ω) := by
  let R := Gauges.roadAtPhase I (labelWorld l') l'.2.1 b ω
  let k : ℝ := l'.2.2.1
  have hx := record_observed_weights I l a H hH hscale R _ l'.2.2.1 hR
    (by linarith : k < k+2) (by dsimp only [k]; linarith) (by dsimp only [k]; linarith) ω
  have hy := record_observed_weights I l a H hH hscale R _ l'.2.2.1 hR
    (by linarith : k+1 < k+2) (by dsimp only [k]; linarith) (by dsimp only [k]; linarith) ω
  unfold anchorComparison
  rw [← recordAnchorCost_congr I.f.h (Gauges.environment I (labelWorld l) ω)
    (observedEnvironment I l a H ω) _ _ _ (P2.roadRecord_length_pos R (by linarith : k < k+2))
    (P2.roadRecord_length_pos R (by linarith : k+1 < k+2)) hx hy]
  exact recordAnchorCost_eq I.f.h _ R k _

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison
