/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.PreservedPeriods

/-! # Uniform envelopes for all actual fixed-phase road intervals

The same envelope covers every selected subinterval in a fixed clock
window, including reversed intervals and pauses at either endpoint.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison

open AhlbergHoffman.Strict.R415.Integrator Roads

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem measurable_phasePeriodDefect (I : Run P p S) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (a : Fin (I.plan.phaseSize : ℕ)) (k : ℤ) :
    Measurable (phasePeriodDefect hPF hp hMoment hμ I w r a k) := by
  let R := Gauges.roadAtPhase I w r a
  let e := Gauges.environment I w
  let B := Gauges.calibration hPF hp hMoment hμ I.f
  have hR := (P1.measurable_road_rule_iff _).mp (Recipes.Integrator.measurable_roadAtPhase I w r a)
  have he : Measurable e := World.measurable_environment _ _
  have hD (u : I.Ω → ℝ) (hu : Measurable u) :
      Measurable (fun ω => defectPrimitive B (e ω) (R ω) (u ω)) := by
    have hc := measurable_interpolate_costPrimitive I e he R hR u hu
    have hb := measurable_occurrencePotential (Gauges.calibration_spec hPF hp hMoment hμ I.f) he hR hu
    convert hc.sub hb using 1
    funext ω
    exact interpolateSequence_sub_sequence _ _ _
  have hu := Roads.measurable_cutParameter hR (k : ℝ)
  have hv := Roads.measurable_cutParameter hR ((k : ℝ) + 1)
  have heq : phasePeriodDefect hPF hp hMoment hμ I w r a k =
      (fun ω => defectPrimitive B (e ω) (R ω) (cutParameter (R ω) ((k : ℝ)+1)) -
        defectPrimitive B (e ω) (R ω) (cutParameter (R ω) k)) := by
    funext ω
    exact intervalDefect_eq_primitive B (e ω) (R ω)
      (monotone_cutParameter (R ω) (by linarith))
  rw [heq]
  exact (hD _ hv).sub (hD _ hu)

def phaseEnvelope (I : Run P p S) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (a : Fin (I.plan.phaseSize : ℕ))
    (i j : ℤ) (ω : I.Ω) : ℝ :=
  ∑ k ∈ Finset.Icc i j, phasePeriodDefect hPF hp hMoment hμ I w r a k ω

theorem integrable_phaseEnvelope (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (a : Fin (I.plan.phaseSize : ℕ)) (i j : ℤ) :
    Integrable (phaseEnvelope hPF hp hMoment hμ I w r a i j) (I.Q F) :=
  integrable_finsetSum _ (fun k _ => (phasePeriodDefect_moments hPF hp hMoment hμ I hdiv w r a k).1)

theorem integral_phaseEnvelope_le (I : Run P p S)
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (a : Fin (I.plan.phaseSize : ℕ)) (i j : ℤ) :
    (∫ ω, phaseEnvelope hPF hp hMoment hμ I w r a i j ω ∂I.Q F) ≤
      ((Finset.Icc i j).card : ℝ) * I.β := by
  unfold phaseEnvelope
  rw [integral_finsetSum _ (fun k _ => (phasePeriodDefect_moments hPF hp hMoment hμ I hdiv w r a k).1)]
  calc
    _ ≤ ∑ _k ∈ Finset.Icc i j, I.β := Finset.sum_le_sum (fun k _ =>
      (phasePeriodDefect_moments hPF hp hMoment hμ I hdiv w r a k).2)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem phaseEnvelope_eq (I : Run P p S) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (a : Fin (I.plan.phaseSize : ℕ))
    {i j : ℤ} (hij : i ≤ j) (ω : I.Ω) :
    let B := Gauges.calibration hPF hp hMoment hμ I.f
    let e := Gauges.environment I w ω
    let R := Gauges.roadAtPhase I w r a ω
    phaseEnvelope hPF hp hMoment hμ I w r a i j ω =
      defectPrimitive B e R (cutParameter R (j+1 : ℤ)) -
        defectPrimitive B e R (cutParameter R i) := by
  intro B e R
  have he (k : ℤ) : phasePeriodDefect hPF hp hMoment hμ I w r a k ω =
      defectPrimitive B e R (cutParameter R (k+1 : ℤ)) -
        defectPrimitive B e R (cutParameter R k) := by
    change intervalDefect B e R (cutParameter R k) (cutParameter R ((k : ℝ)+1)) = _
    simp only [Int.cast_add, Int.cast_one]
    exact intervalDefect_eq_primitive B e R (monotone_cutParameter R (by linarith))
  change (∑ k ∈ Finset.Icc i j, phasePeriodDefect hPF hp hMoment hμ I w r a k ω) = _
  simp_rw [he]
  exact sum_Icc_telescope (fun k : ℤ => defectPrimitive B e R (cutParameter R k)) hij

/-- One probability-one event controls every pair of occurrence parameters
in this window. No uncountable intersection of per-parameter events is used. -/
theorem ae_phaseInterval_error_le (I : Run P p S) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (a : Fin (I.plan.phaseSize : ℕ))
    {i j : ℤ} (hij : i ≤ j) :
    ∀ᵐ ω ∂I.Q F, ∀ u v : ℝ,
      let R := Gauges.roadAtPhase I w r a ω
      R.1.2 u ∈ Icc (i : ℝ) j → R.1.2 v ∈ Icc (i : ℝ) j →
      |signedCost I.f.h (Gauges.environment I w ω) R u v -
        (occurrencePotential (Gauges.calibration hPF hp hMoment hμ I.f)
          (Gauges.environment I w ω) R v - I.f.h (walkPoint R v)) +
        (occurrencePotential (Gauges.calibration hPF hp hMoment hμ I.f)
          (Gauges.environment I w ω) R u - I.f.h (walkPoint R u))| ≤
        phaseEnvelope hPF hp hMoment hμ I w r a i j ω := by
  have hm := Recipes.Integrator.measurePreserving_environment hPF I w
  filter_upwards [hm.quasiMeasurePreserving.ae
    (Gauges.calibration_spec hPF hp hMoment hμ I.f).ae_edge_domination] with ω hω
  intro u v R hu hv
  let B := Gauges.calibration hPF hp hMoment hμ I.f
  let e := Gauges.environment I w ω
  have hmono : Monotone (defectPrimitive B e R) := monotone_defectPrimitive
    (fun k => (le_abs_self _).trans (hω _ _ (R.2.1 k)))
  have hcu := (P1.cutParameter_le_iff R i u).mpr hu.1
  have hcv := (P1.cutParameter_le_iff R i v).mpr hv.1
  have hcu' := ((P1.lt_cutParameter_iff R (j+1 : ℤ) u).mpr
    (hu.2.trans_lt (by exact_mod_cast (show j < j+1 by omega)))).le
  have hcv' := ((P1.lt_cutParameter_iff R (j+1 : ℤ) v).mpr
    (hv.2.trans_lt (by exact_mod_cast (show j < j+1 by omega)))).le
  have he : signedCost I.f.h e R u v -
      (occurrencePotential B e R v - I.f.h (walkPoint R v)) +
      (occurrencePotential B e R u - I.f.h (walkPoint R u)) =
      defectPrimitive B e R v - defectPrimitive B e R u := by
    simp only [signedCost, defectPrimitive, interpolateSequence_sub_sequence,
      occurrencePotential, map_sub]
    ring
  rw [he, phaseEnvelope_eq hPF hp hMoment hμ I w r a hij]
  exact abs_sub_le_iff.mpr ⟨sub_le_sub (hmono hcv') (hmono hcu),
    sub_le_sub (hmono hcu') (hmono hcv)⟩

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison
