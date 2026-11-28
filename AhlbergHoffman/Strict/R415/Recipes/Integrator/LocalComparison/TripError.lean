/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.TripLocal
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.IntervalControls

/-! # Calibration accounting for the actual local trips

The centered calibration values
cancel at the actual common vertices, in the one comparison completion.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison

open AhlbergHoffman.Strict.R415.Integrator Roads Deterministic.Slots

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem phasePotential_centered_at_world (I : Run P p S) (l l' : I.Λ)
    (hw : labelWorld l = labelWorld l') (b' : Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) :
    phasePotential hPF hp hMoment hμ I l' b' ω =
      centeredValue I.f.h (Gauges.calibration hPF hp hMoment hμ I.f)
        (Gauges.environment I (labelWorld l) ω) (Gauges.roadAtPhase I (labelWorld l') l'.2.1 b' ω)
        (phaseAnchorParameter I l' b' ω) := by
  have he := congrArg (fun w => Gauges.environment I w ω) hw.symm
  unfold phasePotential
  rw [he]
  rfl

theorem directComparison_error (I : Run P p S) (l l' : I.Λ)
    (hw : labelWorld l = labelWorld l') (a b b' : Fin (I.plan.phaseSize : ℕ))
    (H : ℕ) (hH : 64 ≤ H)
    (hscale : ‖(networkFrame I.plan.g).toContinuousLinearMap‖ ≤ (I.n : ℝ))
    (hne : Gauges.copyOrientation I l.2.1 ≠ Gauges.copyOrientation I l'.2.1)
    (q : comparisonTracking I l l' b b') (E₁ E₂ : ℝ)
    (hR : IntervalControl I.f.h (Gauges.calibration hPF hp hMoment hμ I.f)
      (Gauges.environment I (labelWorld l) q.1) (Gauges.roadAtPhase I (labelWorld l) l.2.1 b q.1) l.2.2.1 E₁)
    (hS : IntervalControl I.f.h (Gauges.calibration hPF hp hMoment hμ I.f)
      (Gauges.environment I (labelWorld l) q.1) (Gauges.roadAtPhase I (labelWorld l') l'.2.1 b' q.1) l'.2.2.1 E₂) :
    |directComparison I l l' a b b' H hne q -
      (phasePotential hPF hp hMoment hμ I l' b' q.1 - phasePotential hPF hp hMoment hμ I l b q.1)| ≤ E₁+E₂ := by
  let x := directPair I l l' b b' hne q
  let ij := P1.canonicalWindowPair _ _ _ _ x
  have hij := (P1.canonicalWindowPair_spec _ _ _ _ x).1
  have hr := hR (phaseAnchorParameter I l b q.1) (ij.1 : ℝ)
    (phaseAnchor_window I l b q.1) ⟨hij.1,hij.2.1⟩
  have hs := hS (phaseAnchorParameter I l' b' q.1) (ij.2 : ℝ)
    (phaseAnchor_window I l' b' q.1) ⟨hij.2.2.1,hij.2.2.2.1⟩
  have hcross : centeredValue I.f.h (Gauges.calibration hPF hp hMoment hμ I.f)
      (Gauges.environment I (labelWorld l) q.1) (Gauges.roadAtPhase I (labelWorld l) l.2.1 b q.1) ij.1 =
      centeredValue I.f.h (Gauges.calibration hPF hp hMoment hμ I.f)
      (Gauges.environment I (labelWorld l) q.1) (Gauges.roadAtPhase I (labelWorld l') l'.2.1 b' q.1) ij.2 :=
    centeredValue_eq_of_vertex_eq I.f.h _ _ _ _ ij.1 ij.2 hij.2.2.2.2
  rw [hcross] at hr
  rw [directComparison_eq I l l' a b b' H hH hscale hne q,
    phasePotential_centered_at_world hPF hp hMoment hμ I l l' hw b' q.1,
    phasePotential_centered_at_world hPF hp hMoment hμ I l l rfl b q.1]
  exact two_interval_error hr hs

theorem joinedComparison_error (I : Run P p S) (l l' : I.Λ)
    (hw : labelWorld l = labelWorld l') (a b b' : Fin (I.plan.phaseSize : ℕ))
    (H : ℕ) (hH : 64 ≤ H)
    (hscale : ‖(networkFrame I.plan.g).toContinuousLinearMap‖ ≤ (I.n : ℝ))
    (ho : Gauges.copyOrientation I l.2.1 = Gauges.copyOrientation I l'.2.1)
    (q : comparisonTracking I l l' b b') (E₁ E₂ E₃ : ℝ)
    (hR : IntervalControl I.f.h (Gauges.calibration hPF hp hMoment hμ I.f)
      (Gauges.environment I (labelWorld l) q.1) (Gauges.roadAtPhase I (labelWorld l) l.2.1 b q.1) l.2.2.1 E₁)
    (hS : IntervalControl I.f.h (Gauges.calibration hPF hp hMoment hμ I.f)
      (Gauges.environment I (labelWorld l) q.1) (Gauges.roadAtPhase I (labelWorld l') l'.2.1 b' q.1) l'.2.2.1 E₂)
    (hU : IntervalControl I.f.h (Gauges.calibration hPF hp hMoment hμ I.f)
      (Gauges.environment I (labelWorld l) q.1) (auxRoad I l q.1) 0 E₃) :
    |joinedComparison I l l' a b b' H ho q -
      (phasePotential hPF hp hMoment hμ I l' b' q.1 - phasePotential hPF hp hMoment hμ I l b q.1)| ≤ E₁+E₂+E₃ := by
  let x := leftAuxPair I l l' b b' q
  let y := rightAuxPair I l l' b b' ho q
  let ij := P1.canonicalWindowPair _ _ _ _ x
  let i'j' := P1.canonicalWindowPair _ _ _ _ y
  have hij := (P1.canonicalWindowPair_spec _ _ _ _ x).1
  have hij' := (P1.canonicalWindowPair_spec _ _ _ _ y).1
  have hr := hR (phaseAnchorParameter I l b q.1) (ij.1 : ℝ)
    (phaseAnchor_window I l b q.1) ⟨hij.1,hij.2.1⟩
  have hs := hS (phaseAnchorParameter I l' b' q.1) (i'j'.1 : ℝ)
    (phaseAnchor_window I l' b' q.1) ⟨hij'.1,hij'.2.1⟩
  have hu := hU (ij.2 : ℝ) (i'j'.2 : ℝ)
    (by simpa only [Int.cast_zero] using (show
      (auxRoad I l q.1).1.2 (ij.2 : ℝ) ∈ Icc ((0 : ℝ)-8) (0+8) from ⟨hij.2.2.1,hij.2.2.2.1⟩))
    (by simpa only [Int.cast_zero] using (show
      (auxRoad I l q.1).1.2 (i'j'.2 : ℝ) ∈ Icc ((0 : ℝ)-8) (0+8) from ⟨hij'.2.2.1,hij'.2.2.2.1⟩))
  have hcross : centeredValue I.f.h (Gauges.calibration hPF hp hMoment hμ I.f)
      (Gauges.environment I (labelWorld l) q.1) (Gauges.roadAtPhase I (labelWorld l) l.2.1 b q.1) ij.1 =
      centeredValue I.f.h (Gauges.calibration hPF hp hMoment hμ I.f)
      (Gauges.environment I (labelWorld l) q.1) (auxRoad I l q.1) ij.2 :=
    centeredValue_eq_of_vertex_eq I.f.h _ _ _ _ ij.1 ij.2 hij.2.2.2.2
  have hcross' : centeredValue I.f.h (Gauges.calibration hPF hp hMoment hμ I.f)
      (Gauges.environment I (labelWorld l) q.1) (Gauges.roadAtPhase I (labelWorld l') l'.2.1 b' q.1) i'j'.1 =
      centeredValue I.f.h (Gauges.calibration hPF hp hMoment hμ I.f)
      (Gauges.environment I (labelWorld l) q.1) (auxRoad I l q.1) i'j'.2 :=
    centeredValue_eq_of_vertex_eq I.f.h _ _ _ _ i'j'.1 i'j'.2 hij'.2.2.2.2
  rw [hcross] at hr
  rw [hcross'] at hs
  rw [joinedComparison_eq I l l' a b b' H hH hscale ho q,
    phasePotential_centered_at_world hPF hp hMoment hμ I l l' hw b' q.1,
    phasePotential_centered_at_world hPF hp hMoment hμ I l l rfl b q.1]
  exact three_interval_error hr hs hu

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison
