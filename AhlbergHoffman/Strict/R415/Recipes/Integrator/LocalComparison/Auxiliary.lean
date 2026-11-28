/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.FixedAnchors

/-! # A transverse comparison road on the same world

No independence between roads is
needed. This road uses the actual input rule in the comparison completion.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison

open AhlbergHoffman.Strict.R415.Integrator Roads Deterministic.Slots

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

def auxDirection (I : Run P p S) (l : I.Λ) : Fin 2 := Gauges.transverse (Gauges.copyOrientation I l.2.1)

def auxRoad (I : Run P p S) (l : I.Λ) : I.Ω → ParametrizedWalk :=
  World.road (inputRoad I (auxDirection I l)) (Gauges.retained I (labelWorld l))
    (labelWorld l) l.2.1 (nominalSite I l)

theorem aux_origin_window (I : Run P p S) (l : I.Λ) :
    WindowOrigin I (Gauges.nominalPoint I l) (auxDirection I l) 0 (nominalSite I l) := by
  simp only [WindowOrigin, Gauges.nominalPoint, nominalSite, sub_self, smul_zero, map_zero,
    Int.cast_zero, zero_smul, add_zero, norm_zero]
  norm_num

theorem auxRecord_local (I : Run P p S) (l : I.Λ) (a : Fin (I.plan.phaseSize : ℕ))
    (H : ℕ) (hH : 64 ≤ H)
    (hscale : ‖(networkFrame I.plan.g).toContinuousLinearMap‖ ≤ (I.n : ℝ))
    (u v : ℝ) (huv : u ≤ v) (hu : -9 ≤ u) (hv : v ≤ 9) :
    Measurable[World.observation (localSpatial I (labelWorld l) a H (Gauges.registration I a l))]
      (fun ω => (roadRecord (auxRoad I l ω) u v huv).2) :=
  worldRecord_local I l a H hH hscale (auxDirection I l) 0 (nominalSite I l)
    (aux_origin_window I l) _ _ _ u v huv (by simpa only [Int.cast_zero, zero_sub] using hu)
    (by simpa only [Int.cast_zero, zero_add] using hv)

theorem ae_aux_tracking (hPF : IsIIDWeights P F) (I : Run P p S) (l : I.Λ) :
    ∀ᵐ ω ∂I.Q F, TracksAt I (Gauges.nominalPoint I l) (auxDirection I l) 0 (auxRoad I l ω) 4 := by
  filter_upwards [Recipes.Integrator.ae_world_road_tracking hPF I
    (inputRoad I (auxDirection I l)) (Gauges.retained I (labelWorld l))
    (labelWorld l) l.2.1 (nominalSite I l)] with ω hω
  intro u
  let E : Plane := (1 / (I.n : ℝ)) • (walkPoint (auxRoad I l ω) u-toPlane (nominalSite I l)) -
    (auxRoad I l ω).1.2 u • direction I (auxDirection I l)
  have hE : ‖I.plan.g.frame E‖ ≤ (I.plan.g.s : ℝ)/1000 := hω u
  have hn := (norm_networkFrame_le_two I.plan.g E).trans
    (mul_le_mul_of_nonneg_left hE (by norm_num))
  have hs := geometry_s_lt_real I.plan.g
  dsimp only [E] at hn
  simp only [map_sub, map_smul, networkFrame_direction] at hn
  simpa only [Int.cast_zero, sub_zero, Gauges.nominalPoint, nominalSite, map_sub, map_smul] using
    hn.trans (show 2 * ((I.plan.g.s : ℝ)/1000) ≤ 4 by linarith only [hs])

variable (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

def auxEnvelope (I : Run P p S) (l : I.Λ) : I.Ω → ℝ :=
  periodEnvelope hPF hp hMoment hμ I (auxDirection I l) (labelWorld l)
    l.2.1 (nominalSite I l) (-8) 8

theorem integrable_auxEnvelope (I : Run P p S) (l : I.Λ) :
    Integrable (auxEnvelope hPF hp hMoment hμ I l) (I.Q F) :=
  integrable_periodEnvelope hPF hp hMoment hμ I _ _ _ _ _ _

theorem integral_auxEnvelope_le (I : Run P p S) (l : I.Λ) :
    (∫ ω, auxEnvelope hPF hp hMoment hμ I l ω ∂I.Q F) ≤ 17 * I.β := by
  have h := integral_periodEnvelope_le hPF hp hMoment hμ I (auxDirection I l)
    (labelWorld l) l.2.1 (nominalSite I l) (-8) 8
  norm_num only [Int.card_Icc, Int.reduceSub, Int.reduceAdd, Int.reduceToNat, Nat.cast_ofNat] at h
  exact h

theorem measurable_auxEnvelope (I : Run P p S) (l : I.Λ) :
    Measurable (auxEnvelope hPF hp hMoment hμ I l) := by
  let R := auxRoad I l
  let e := Gauges.environment I (labelWorld l)
  let B := Gauges.calibration hPF hp hMoment hμ I.f
  have hR := (P1.measurable_road_rule_iff _).mp
    (World.measurable_road (inputRoad I (auxDirection I l)) (Gauges.retained I (labelWorld l))
      (labelWorld l) l.2.1 (nominalSite I l))
  have he : Measurable e := World.measurable_environment _ _
  have hD (u : I.Ω → ℝ) (hu : Measurable u) :
      Measurable (fun ω => defectPrimitive B (e ω) (R ω) (u ω)) := by
    have hc := measurable_interpolate_costPrimitive I e he R hR u hu
    have hb := measurable_occurrencePotential (Gauges.calibration_spec hPF hp hMoment hμ I.f) he hR hu
    convert hc.sub hb using 1
    funext ω
    exact interpolateSequence_sub_sequence _ _ _
  unfold auxEnvelope periodEnvelope
  apply Finset.measurable_sum
  intro k _
  have heq : worldPeriodDefect I (inputRoad I (auxDirection I l)) B
      (Gauges.retained I (labelWorld l)) (labelWorld l) l.2.1 (nominalSite I l) k =
      (fun ω => defectPrimitive B (e ω) (R ω) (cutParameter (R ω) ((k : ℝ)+1)) -
        defectPrimitive B (e ω) (R ω) (cutParameter (R ω) k)) := by
    funext ω
    exact intervalDefect_eq_primitive B (e ω) (R ω) (monotone_cutParameter _ (by linarith))
  rw [heq]
  exact (hD _ (Roads.measurable_cutParameter hR ((k : ℝ)+1))).sub
    (hD _ (Roads.measurable_cutParameter hR k))

theorem spatialMeasurable_auxEnvelope (I : Run P p S) (l : I.Λ) :
    Measurable[spatialSigma I] (auxEnvelope hPF hp hMoment hμ I l) := by
  convert (measurable_auxEnvelope hPF hp hMoment hμ I l).comp (measurable_spatialProjection I) using 1
  funext ω
  simp only [Function.comp_def, auxEnvelope, periodEnvelope, worldPeriodDefect, World.road,
    input_spatialProjection, environment_spatialProjection]

theorem ae_auxEnvelope_nonneg (I : Run P p S) (l : I.Λ) :
    ∀ᵐ ω ∂I.Q F, 0 ≤ auxEnvelope hPF hp hMoment hμ I l ω := by
  have hm := Recipes.Integrator.measurePreserving_environment hPF I (labelWorld l)
  filter_upwards [hm.quasiMeasurePreserving.ae
    (Gauges.calibration_spec hPF hp hMoment hμ I.f).ae_edge_domination] with ω hω
  unfold auxEnvelope periodEnvelope
  apply Finset.sum_nonneg
  intro k _
  exact intervalDefect_nonneg (fun j => (le_abs_self _).trans (hω _ _ _))
    (monotone_cutParameter _ (by linarith))

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison
