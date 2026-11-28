/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection.AnnularTuple
import Mathlib.Tactic

/-! # The annular candidate tuple of the source data

The regular event contains the tracking clause (`roadsTracked_of_regular`). For the source design
`R = candidateRadius 66 m = 5 495 530 100 m` (`candidateRadius_66`), the separation is
`439 642 404` (`sourceDesign_separation`), the terminal radius is `H = R/2` and the exit scale
`K = 100 (R + 1)`; with `m = sourceCandidates p ≥ 4` the `m` annuli fit in the terminal ball, so
`annular_tuple_core` applies (`annular_candidate_tuple_of`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection

open Integrator Recipes Recipes.Access Recipes.Extraction

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem candidateRadius_66 (m : ℕ) : candidateRadius 66 m = 5495530100 * m := by
  simp only [candidateRadius, RealizedAccess.envelopeRadius, cutWindow]
  ring

theorem sourceDesign_separation {f : FlatFace μ} (g : RoadGeometry f) (o : Fin 2) (m : ℕ) :
    (sourceDesign p g o 66 m).separation = 439642404 := by
  simp only [sourceDesign, RealizedAccess.envelopeRadius, cutWindow]

theorem regularRaw_of_regular
    {t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants}
    (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) {ω : I.Ω}
    (hω : ω ∈ regular hPF hp hMoment hμ I) : ω ∈ regularRaw hPF hp hMoment hμ I := by
  by_contra h
  exact hω (subset_toMeasurable _ _ h)

theorem roadsTracked_of_regular
    {t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants}
    (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) {ω : I.Ω}
    (hω : ω ∈ regular hPF hp hMoment hμ I) (o : Fin 2) : RoadsTracked I o ω :=
  fun l u => (regularRaw_of_regular hPF hp hMoment hμ I hω).1 o l u

/-- **The annular candidate tuple for the source data.** -/
theorem annular_candidate_tuple_of
    {t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants}
    (I : Run P p (sourceSchedule hPF hp hMoment hμ t))
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : (100 : ℝ) * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ ((I.n : ℕ) : ℝ))
    (o : Fin 2) {z : ℤ × ℤ} (γ : grid.Walk 0 z) {Mf N : ℕ}
    (fp : Geometry.FinePartition (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      (fineAt hPF hp hMoment hμ I o).ϱ 0 γ.length Mf)
    (marks : Geometry.ExitChain (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      (fineAt hPF hp hMoment hμ I o).K 0 γ.length N)
    (ω : I.Ω) (hω : ω ∈ regular hPF hp hMoment hμ I) (i : Fin N)
    (hgood : ¬ terminalGood I o γ (fineAt hPF hp hMoment hμ I o) fp (marks.time i.castSucc)
      (marks.time i.succ)) :
    ∃ J ∈ separatedTuples (designAt hPF hp hMoment hμ I o),
      ∀ j : Fin ((designAt hPF hp hMoment hμ I o).candidates : ℕ),
        ∃ k ∈ cutCandidates I o (candidatesAt hPF hp hMoment hμ I) γ
            (fineAt hPF hp hMoment hμ I o) fp (marks.time i.castSucc) (marks.time i.succ) ω,
          (⌊Geometry.walkCoordinates (sourceFrame I o) I.n γ (k : ℝ) 0⌋,
            ⌊Geometry.walkCoordinates (sourceFrame I o) I.n γ (k : ℝ) 1⌋) =
          (⌊Geometry.walkCoordinates (sourceFrame I o) I.n γ (marks.time i.succ) 0⌋,
            ⌊Geometry.walkCoordinates (sourceFrame I o) I.n γ (marks.time i.succ) 1⌋) +
            markOffset (designAt hPF hp hMoment hμ I o).markRadius (J j) := by
  have hH : (fineAt hPF hp hMoment hμ I o).H =
      ((candidateRadius 66 (sourceCandidates p) : ℕ) : ℝ) / 2 := rfl
  have hK : (fineAt hPF hp hMoment hμ I o).K =
      100 * (((candidateRadius 66 (sourceCandidates p) : ℕ) : ℝ) + 1) := rfl
  have hD : designAt hPF hp hMoment hμ I o =
      sourceDesign p I.plan.g o 66 (sourceCandidates p) := rfl
  have hm4 : 4 ≤ sourceCandidates p := le_max_left _ _
  have hm4r : (4 : ℝ) ≤ sourceCandidates p := by exact_mod_cast hm4
  have hRr : ((candidateRadius 66 (sourceCandidates p) : ℕ) : ℝ) =
      5495530100 * (sourceCandidates p : ℝ) := by
    rw [candidateRadius_66]
    push_cast
    ring
  have hc : ((sourceDesign p I.plan.g o 66 (sourceCandidates p)).candidates : ℕ) =
      sourceCandidates p := max_eq_right hm4
  refine annular_tuple_core I o (roadsTracked_of_regular hPF hp hMoment hμ I hω o) hdiv hfine
    _ γ _ fp marks i hgood _ ?_ ?_ ?_
  · rw [hH, hK, hRr]
    linarith
  · rw [hH, hD]
    change ((candidateRadius 66 (sourceCandidates p) : ℕ) : ℝ) / 2 + 2 ≤
      ((candidateRadius 66 (sourceCandidates p) : ℕ) : ℝ)
    rw [hRr]
    linarith
  · rw [hH, hD, hc, sourceDesign_separation, hRr]
    push_cast
    linarith

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCutSelection
