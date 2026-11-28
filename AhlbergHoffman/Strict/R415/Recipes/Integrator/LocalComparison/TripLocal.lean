/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Trips

/-! # Local measurability of the actual comparison trips

No absolute occurrence origin,
tracking event, or calibration is inserted into the local observation.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison

open AhlbergHoffman.Strict.R415.Integrator Roads Deterministic.Slots

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

@[instance_reducible] def trackingSigma (I : Run P p S) (l l' : I.Λ)
    (a b b' : Fin (I.plan.phaseSize : ℕ)) (H : ℕ) :
    MeasurableSpace (comparisonTracking I l l' b b') :=
  MeasurableSpace.comap (fun q : comparisonTracking I l l' b b' =>
    localObservation I (localSpatial I (labelWorld l) a H (Gauges.registration I a l)) q.1) inferInstance

theorem measurable_tracking_coe (I : Run P p S) (l l' : I.Λ)
    (a b b' : Fin (I.plan.phaseSize : ℕ)) (H : ℕ) :
    Measurable[trackingSigma I l l' a b b' H,
      World.observation (localSpatial I (labelWorld l) a H (Gauges.registration I a l))]
      ((↑) : comparisonTracking I l l' b b' → I.Ω) := by
  rw [← comap_localObservation]
  exact measurable_comap_iff.mpr (comap_measurable _)

theorem measurable_directComparison (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (l l' : I.Λ)
    (hw : labelWorld l = labelWorld l')
    (a : Fin (I.plan.phaseSize : ℕ))
    (hz : |(Gauges.registration I a l).1 - (Gauges.registration I a l').1| +
      |(Gauges.registration I a l).2 - (Gauges.registration I a l').2| ≤ 1)
    (b b' : Fin (I.plan.phaseSize : ℕ)) (H : ℕ) (hH : 64 ≤ H)
    (hscale : ‖(networkFrame I.plan.g).toContinuousLinearMap‖ ≤ (I.n : ℝ))
    (hne : Gauges.copyOrientation I l.2.1 ≠ Gauges.copyOrientation I l'.2.1) :
    Measurable[trackingSigma I l l' a b b' H] (directComparison I l l' a b b' H hne) := by
  let : MeasurableSpace (comparisonTracking I l l' b b') := trackingSigma I l l' a b b' H
  have hcoe := measurable_tracking_coe I l l' a b b' H
  have hself : |(Gauges.registration I a l).1 - (Gauges.registration I a l).1| +
      |(Gauges.registration I a l).2 - (Gauges.registration I a l).2| ≤ 1 := by simp
  have hR (u v : ℝ) (huv : u ≤ v) (hu : (l.2.2.1 : ℝ)-9 ≤ u) (hv : v ≤ (l.2.2.1 : ℝ)+9) :=
    (phaseRecord_local I hdiv l l rfl a hself b H hH hscale u v huv hu hv).comp hcoe
  have hS (u v : ℝ) (huv : u ≤ v) (hu : (l'.2.2.1 : ℝ)-9 ≤ u) (hv : v ≤ (l'.2.2.1 : ℝ)+9) :=
    (phaseRecord_local I hdiv l l' hw a hz b' H hH hscale u v huv hu hv).comp hcoe
  have hobs := (measurable_observedEnvironment I l a H).comp hcoe
  let x := directPair I l l' b b' hne
  let env := fun q : comparisonTracking I l l' b b' => Gauges.environment I (labelWorld l) q.1
  let obs := fun q : comparisonTracking I l l' b b' => observedEnvironment I l a H q.1
  have hleft := measurable_firstCutCost I.f.h env obs hobs l.2.2.1 l'.2.2.1 x
    (hR _ _ (by linarith) le_rfl le_rfl) (hR _ _ (by linarith) (by linarith) le_rfl)
    (hS _ _ (by linarith) le_rfl le_rfl)
    (fun q => record_observed_weights I l a H hH hscale _ _ _ q.2.1 (by linarith) le_rfl le_rfl q.1)
    (fun q => record_observed_weights I l a H hH hscale _ _ _ q.2.1 (by linarith) (by linarith) le_rfl q.1)
  have hright := measurable_secondCutCost I.f.h env obs hobs l.2.2.1 l'.2.2.1 x
    (hR _ _ (by linarith) le_rfl le_rfl) (hS _ _ (by linarith) le_rfl le_rfl)
    (hS _ _ (by linarith) (by linarith) le_rfl)
    (fun q => record_observed_weights I l a H hH hscale _ _ _ q.2.2.1 (by linarith) le_rfl le_rfl q.1)
    (fun q => record_observed_weights I l a H hH hscale _ _ _ q.2.2.1 (by linarith) (by linarith) le_rfl q.1)
  have has := (measurable_anchorComparison I hdiv l l' hw a hz b' H hH hscale).comp hcoe
  have har := (measurable_anchorComparison I hdiv l l rfl a hself b H hH hscale).comp hcoe
  exact ((hleft.sub hright).add has).sub har

theorem measurable_joinedComparison (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (l l' : I.Λ)
    (hw : labelWorld l = labelWorld l')
    (a : Fin (I.plan.phaseSize : ℕ))
    (hz : |(Gauges.registration I a l).1 - (Gauges.registration I a l').1| +
      |(Gauges.registration I a l).2 - (Gauges.registration I a l').2| ≤ 1)
    (b b' : Fin (I.plan.phaseSize : ℕ)) (H : ℕ) (hH : 64 ≤ H)
    (hscale : ‖(networkFrame I.plan.g).toContinuousLinearMap‖ ≤ (I.n : ℝ))
    (ho : Gauges.copyOrientation I l.2.1 = Gauges.copyOrientation I l'.2.1) :
    Measurable[trackingSigma I l l' a b b' H] (joinedComparison I l l' a b b' H ho) := by
  let : MeasurableSpace (comparisonTracking I l l' b b') := trackingSigma I l l' a b b' H
  have hcoe := measurable_tracking_coe I l l' a b b' H
  have hself : |(Gauges.registration I a l).1 - (Gauges.registration I a l).1| +
      |(Gauges.registration I a l).2 - (Gauges.registration I a l).2| ≤ 1 := by simp
  have hR (u v : ℝ) (huv : u ≤ v) (hu : (l.2.2.1 : ℝ)-9 ≤ u) (hv : v ≤ (l.2.2.1 : ℝ)+9) :=
    (phaseRecord_local I hdiv l l rfl a hself b H hH hscale u v huv hu hv).comp hcoe
  have hS (u v : ℝ) (huv : u ≤ v) (hu : (l'.2.2.1 : ℝ)-9 ≤ u) (hv : v ≤ (l'.2.2.1 : ℝ)+9) :=
    (phaseRecord_local I hdiv l l' hw a hz b' H hH hscale u v huv hu hv).comp hcoe
  have hU (u v : ℝ) (huv : u ≤ v) (hu : -9 ≤ u) (hv : v ≤ 9) :=
    (auxRecord_local I l a H hH hscale u v huv hu hv).comp hcoe
  have hobs := (measurable_observedEnvironment I l a H).comp hcoe
  let x := leftAuxPair I l l' b b'
  let y := rightAuxPair I l l' b b' ho
  let env := fun q : comparisonTracking I l l' b b' => Gauges.environment I (labelWorld l) q.1
  let obs := fun q : comparisonTracking I l l' b b' => observedEnvironment I l a H q.1
  have hleft := measurable_firstCutCost I.f.h env obs hobs l.2.2.1 0 x
    (hR _ _ (by linarith) le_rfl le_rfl) (hR _ _ (by linarith) (by linarith) le_rfl)
    (hU _ _ (by linarith) (by norm_num) (by norm_num))
    (fun q => record_observed_weights I l a H hH hscale _ _ _ q.2.1 (by linarith) le_rfl le_rfl q.1)
    (fun q => record_observed_weights I l a H hH hscale _ _ _ q.2.1 (by linarith) (by linarith) le_rfl q.1)
  have hright := measurable_firstCutCost I.f.h env obs hobs l'.2.2.1 0 y
    (hS _ _ (by linarith) le_rfl le_rfl) (hS _ _ (by linarith) (by linarith) le_rfl)
    (hU _ _ (by linarith) (by norm_num) (by norm_num))
    (fun q => record_observed_weights I l a H hH hscale _ _ _ q.2.2.1 (by linarith) le_rfl le_rfl q.1)
    (fun q => record_observed_weights I l a H hH hscale _ _ _ q.2.2.1 (by linarith) (by linarith) le_rfl q.1)
  have hmid := P1.measurable_selected_vertical_cost_of_records
    (by norm_num : (-9 : ℝ) < 9) (by linarith : (l.2.2.1 : ℝ)-9 < l.2.2.1+9)
    (by linarith : (l'.2.2.1 : ℝ)-9 < l'.2.2.1+9)
    (by norm_num : (-9 : ℝ) < (0-8)) (by norm_num : (0+8 : ℝ) < 9)
    (by linarith : (l.2.2.1 : ℝ)-9 < l.2.2.1-8) (by linarith : (l.2.2.1 : ℝ)+8 < l.2.2.1+9)
    (by norm_num : (-9 : ℝ) < (0-8)) (by norm_num : (0+8 : ℝ) < 9)
    (by linarith : (l'.2.2.1 : ℝ)-9 < l'.2.2.1-8) (by linarith : (l'.2.2.1 : ℝ)+8 < l'.2.2.1+9)
    x y (fun _ => rfl)
    (hU _ _ (by norm_num) le_rfl le_rfl) (hR _ _ (by linarith) le_rfl le_rfl)
    (hS _ _ (by linarith) le_rfl le_rfl) I.f.h env obs hobs
    (fun q => record_observed_weights I l a H hH hscale _ _ 0 q.2.2.2 (by norm_num)
      (by norm_num) (by norm_num) q.1)
  have has := (measurable_anchorComparison I hdiv l l' hw a hz b' H hH hscale).comp hcoe
  have har := (measurable_anchorComparison I hdiv l l rfl a hself b H hH hscale).comp hcoe
  exact (((hleft.sub hright).add hmid).add has).sub har

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison
