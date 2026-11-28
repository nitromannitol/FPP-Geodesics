/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.LocalizedConstruction
public import AhlbergHoffman.Strict.R415.Closure.Defs.Initial
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Wiring
public import AhlbergHoffman.Strict.R415.Closure.Improvement.Replacement
import Mathlib.Tactic

/-! # The replacement estimate for the localized record

A run of the source schedule above the ordered threshold is a run of the ordered schedule, so it
satisfies the numeric side conditions of `OrderedNumeric` (`side_of_ordered`). On the localized
record the charge is exactly the charge recipe of its own `Z`, transitions and spare periods, and
`Improvement.replacementInputs_aligned` (whose structural radius and spare
constant are the ones `OrderedNumeric` bounds) supplies the replacement interface; the replacement
estimate follows from `Recipes.Output.replacementEstimates_of_interface`.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAssembly

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- A run of the source schedule above the ordered threshold, as a run of the ordered schedule
(the constants and plans are the same). -/
def orderedRun {t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants}
    (I : Run P p (sourceSchedule hPF hp hMoment hμ t))
    (hd : (((orderedData hPF hp hMoment hμ).schedule.threshold I.f I.request I.C I.c₀ I.hC
      I.hc₀).1 : ℕ) ∣ (I.n : ℕ))
    (hl : ((orderedData hPF hp hMoment hμ).schedule.threshold I.f I.request I.C I.c₀ I.hC
      I.hc₀).2 ≤ I.n) :
    Run P p (orderedData hPF hp hMoment hμ).schedule where
  f := I.f
  request := I.request
  C := I.C
  c₀ := I.c₀
  hC := I.hC
  hc₀ := I.hc₀
  n := I.n
  divisible := hd
  large := hl
  roads := I.roads
  lower := I.lower
  upper := I.upper

/-- **The numeric side conditions of the ordered schedule hold for every source run above the
ordered threshold.** -/
theorem side_of_ordered {t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants}
    (hside : ∀ J : Run P p (orderedData hPF hp hMoment hμ).schedule, Closure.Improvement.Side J)
    (I : Run P p (sourceSchedule hPF hp hMoment hμ t))
    (hd : (((orderedData hPF hp hMoment hμ).schedule.threshold I.f I.request I.C I.c₀ I.hC
      I.hc₀).1 : ℕ) ∣ (I.n : ℕ))
    (hl : ((orderedData hPF hp hMoment hμ).schedule.threshold I.f I.request I.C I.c₀ I.hC
      I.hc₀).2 ≤ I.n) :
    Closure.Improvement.Side I := by
  have hJ := hside (orderedRun hPF hp hMoment hμ I hd hl)
  exact ⟨hJ.two_links, hJ.geometry_s, hJ.phase_divisor,
    ⟨hJ.local_side.plan, hJ.local_side.divisible, hJ.local_side.large⟩, hJ.fine, hJ.rows⟩

/-- **The replacement inputs at the ordered radius and spare constant**, for every source run. -/
theorem replacementInputs_ordered
    (hnumeric : OrderedNumeric hPF hp hMoment hμ (orderedData hPF hp hMoment hμ))
    {t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants}
    (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) (hI : Closure.Improvement.Side I) :
    ReplacementInputs I F (fun o i => Closure.Improvement.localPrimaryMinimum hPF hp hMoment hμ I o i)
      (Closure.Improvement.localTransition hPF hp hMoment hμ I)
      (Closure.Improvement.localSpare hPF hp hMoment hμ I) (radiusAt hPF hp hMoment hμ I.f) := by
  obtain ⟨-, -, h3, -, -, -, -, h8, -, -, -, -, -, -, h15⟩ := hnumeric
  have hspec := Classical.choose_spec (Classical.choose_spec
    (Closure.Improvement.replacementInputs_aligned hPF hp hMoment hμ (F := F)))
  obtain ⟨hH, hCnet, -⟩ := h3 I.f I.request
  have hH' : I.plan.H = 66 := hH
  have hCnet' : I.plan.Cnet = 100 := hCnet
  obtain ⟨hr64, hrad⟩ := h8 I.f
  have hrad' : 64 + 2 * Classical.choose
      (Closure.Improvement.replacementInputs_aligned hPF hp hMoment hμ (F := F)) 66 <
      ((orderedData hPF hp hMoment hμ).radius I.f : ℝ) := hrad
  obtain ⟨-, -, -, hCV, -⟩ := h15 I.f I.request
  have hRr : radiusAt hPF hp hMoment hμ I.f = (orderedData hPF hp hMoment hμ).radius I.f :=
    max_eq_right hr64
  exact hspec _ I hI (radiusAt hPF hp hMoment hμ I.f) (by
      rw [hH', hRr]
      exact hrad') (by
      show Classical.choose (Classical.choose_spec
          (Closure.Improvement.replacementInputs_aligned hPF hp hMoment hμ (F := F)))
        I.f I.plan.H I.plan.Cnet ≤ I.constants.CV
      rw [hH', hCnet']
      exact hCV)

/-- **The replacement estimate for the localized record.** Its charge is exactly the charge recipe;
the interface comes from `Improvement.replacementInputs_aligned` at the ordered radius and spare
constant. -/
theorem h6_localized (hnumeric : OrderedNumeric hPF hp hMoment hμ (orderedData hPF hp hMoment hμ))
    (t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants)
    (hside : ∀ I : Run P p (sourceSchedule hPF hp hMoment hμ t), Closure.Improvement.Side I) :
    H6 (F := F) (localizedConstruction hPF hp hMoment hμ t) := by
  intro I hP M hM _
  have hRI := replacementInputs_ordered hPF hp hMoment hμ hnumeric I (hside I)
  obtain ⟨-, hB, -, -, -, -, -, h8, -, -, -, -, -, -, h15⟩ := hnumeric
  obtain ⟨hr64, -⟩ := h8 I.f
  obtain ⟨-, -, -, -, -, -, -, hδ, -, -, -, -, hHs, hGs, hLs, hK⟩ := h15 I.f I.request
  have hRr : radiusAt hPF hp hMoment hμ I.f = (orderedData hPF hp hMoment hμ).radius I.f :=
    max_eq_right hr64
  have hZ : (localizedFieldsAt hPF hp hMoment hμ I).Z =
      fun o i => Closure.Improvement.localPrimaryMinimum hPF hp hMoment hμ I o i := by
    funext o i
    exact Closure.Improvement.Z_eq_localPrimaryMinimum hPF hp hMoment hμ I _ rfl rfl rfl rfl o i
  have hcharge : (localizedFieldsAt hPF hp hMoment hμ I).charge =
      Recipes.Output.charge I (radiusAt hPF hp hMoment hμ I.f)
        (localizedFieldsAt hPF hp hMoment hμ I).Z (localizedFieldsAt hPF hp hMoment hμ I).transition
        (Closure.Improvement.localSpare hPF hp hMoment hμ I) := by
    rw [hZ]
    rfl
  have hM0 : 0 ≤ I.plan.M₀ := (hB I.f I.request).M₀_pos.le
  have hsideR : Recipes.Output.ReplacementSide I (radiusAt hPF hp hMoment hμ I.f) := by
    refine ⟨le_max_left _ _, hM0, hδ.le, hK, ?_, ?_, ?_⟩ <;> rw [hRr]
    · exact hHs
    · exact hGs
    · exact hLs
  have hmZ (o : Fin 2) (j : ℤ) :
      Measurable (Closure.Improvement.localPrimaryMinimum hPF hp hMoment hμ I o j) := by
    have hm := Closure.Improvement.measurable_localFields hPF hp hMoment hμ (F := F) _ I o j
    exact hm.1.min (((hm.2.2.2.2.2.2 (Links.primaryLink I o)).div_const _).add hm.2.1)
  have hmS (o : Fin 2) (j : ℤ) :
      Measurable (Closure.Improvement.localSpare hPF hp hMoment hμ I o j) :=
    (Closure.Improvement.measurable_localFields hPF hp hMoment hμ (F := F) _ I o j).2.2.2.1
  have hiZ (o : Fin 2) (j : ℤ) :
      Integrable (Closure.Improvement.localPrimaryMinimum hPF hp hMoment hμ I o j) (I.Q F) := by
    have h : Integrable ((localizedFieldsAt hPF hp hMoment hμ I).Z o j) (I.Q F) :=
      hP.integrable_Z o j
    rw [hZ] at h
    exact h
  refine Recipes.Output.replacementEstimates_of_interface (localizedFieldsAt hPF hp hMoment hμ I)
    (radiusAt hPF hp hMoment hμ I.f) (Closure.Improvement.localSpare hPF hp hMoment hμ I) hcharge
    hsideR ?_ hP (hM0.trans (P7.lower_bound_dyadicMenu hM0 hM))
  rw [hZ]
  exact ⟨hmZ, hRI.measurable_transition, hmS, hiZ, hRI.integrable_spare, hRI.spare_mean,
    hRI.stationary, hRI.indep_flag, hRI.indep_test, hRI.indep_spare⟩

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAssembly
