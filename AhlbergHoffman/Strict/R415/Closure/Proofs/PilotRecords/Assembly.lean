/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords.SourceSkeleton
import Mathlib.Tactic

/-! # The source record of a template

In the metric event of its orientation, a template has a long geodesic, its maximal `K`-exit
marks (at least one, since the target lies at scaled distance at least `K`, by a source-scale
clause) and a fine partition (with at least one interval) (`exists_source_geodesic_data`). The
source record of these data satisfies every clause of `Record.Spec`: all but the first-row bound are
the record properties proved in the other files of `PilotRecords`; the first row is a skeleton row,
at most `R' N ≤ columns²` (`phasedRecord_first_row`, by two source-scale clauses).
-/

@[expose] public noncomputable section

open MeasureTheory Finset
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Extraction

section Source

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
  {t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants}

/-- **The geodesic data of a source template** in the metric event of its orientation: a long
geodesic, its maximal `K`-exit marks (at least one) with the residual bound, and a fine partition
with at least one interval. -/
theorem exists_source_geodesic_data
    (hnum : OrderedNumeric hPF hp hMoment hμ (orderedData hPF hp hMoment hμ))
    (I : Run P p (sourceSchedule hPF hp hMoment hμ t))
    (hinit : initialBounds hPF hp hMoment hμ I) (o : Fin 2) (ω : I.Ω)
    (hmet : RealizedAccess.environment I o ω ∈ metricAt hPF hp hMoment hμ I o) :
    ∃ γ : grid.Walk 0 (extractionTargetAt (orientEnd I.f o) I.plan.lengthPower (I.n : ℕ)),
      walkCost (RealizedAccess.environment I o ω) γ =
        passageTime (RealizedAccess.environment I o ω) 0
          (extractionTargetAt (orientEnd I.f o) I.plan.lengthPower (I.n : ℕ)) ∧
      (γ.length : ℝ) ≤ lengthConstant P F μ (min p 2) *
        latticeL1 (extractionTargetAt (orientEnd I.f o) I.plan.lengthPower (I.n : ℕ)) ∧
      ∃ N : ℕ, ∃ marks : Geometry.ExitChain (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
          (fineAt hPF hp hMoment hμ I o).K 0 γ.length N, 0 < N ∧
        (∀ u ∈ Set.Icc (marks.time (Fin.last N)) (γ.length : ℝ),
          dist (Geometry.walkCoordinates (sourceFrame I o) I.n γ u)
            (Geometry.walkCoordinates (sourceFrame I o) I.n γ (marks.time (Fin.last N))) <
            (fineAt hPF hp hMoment hμ I o).K) ∧
        ∃ Mf : ℕ, ∃ _fp : Geometry.FinePartition
          (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
          (fineAt hPF hp hMoment hμ I o).ϱ 0 γ.length Mf, 0 < Mf := by
  obtain ⟨⟨γ, hgeo, hlen⟩, -, -⟩ := hmet
  obtain ⟨-, -, -, -, -, g6, -, -, -, -, -, -, g13, -⟩ :=
    sourceGeometry_run hPF hp hMoment hμ hnum I o
  have hsc : sourceScale (F := F) I o (shapeAt hPF hp hMoment hμ I o)
      (fineAt hPF hp hMoment hμ I o) := hnum.2.2.2.2.2.1 (initialRun hPF hp hMoment hμ I hinit) o
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, s24, -⟩ := hsc
  have hframe : sourceFrame I o = orientedFrame I.plan.g o :=
    ContinuousLinearEquiv.ext (funext (sourceFrame_apply I o))
  have hfar : (fineAt hPF hp hMoment hμ I o).K ≤ ‖sourceFrame I o ((1 / ((I.n : ℕ) : ℝ)) •
      toPlane (extractionTargetAt (orientEnd I.f o) I.plan.lengthPower (I.n : ℕ)))‖ := by
    rw [hframe]; exact s24
  have hnR : (0 : ℝ) < ((I.n : ℕ) : ℝ) := by exact_mod_cast I.n.pos
  have hlip := Geometry.walkCoordinates_lipschitz (sourceFrame I o) hnR γ
  have hzero : toPlane (0 : ℤ × ℤ) = 0 := by ext j; fin_cases j <;> simp [toPlane]
  have hwc0 : Geometry.walkCoordinates (sourceFrame I o) ((I.n : ℕ) : ℝ) γ (0 : ℝ) = 0 := by
    have := Geometry.walkCoordinates_natCast (sourceFrame I o) ((I.n : ℕ) : ℝ) γ 0
    rw [Nat.cast_zero] at this
    rw [this, SimpleGraph.Walk.getVert_zero, hzero, smul_zero, map_zero]
  have hwcend : Geometry.walkCoordinates (sourceFrame I o) ((I.n : ℕ) : ℝ) γ (γ.length : ℝ) =
      sourceFrame I o ((1 / ((I.n : ℕ) : ℝ)) •
        toPlane (extractionTargetAt (orientEnd I.f o) I.plan.lengthPower (I.n : ℕ))) := by
    rw [Geometry.walkCoordinates_natCast, SimpleGraph.Walk.getVert_length]
  obtain ⟨N, marks, hres, -⟩ := Geometry.exists_exit_marks
    (Geometry.walkCoordinates (sourceFrame I o) ((I.n : ℕ) : ℝ) γ) hlip g6
    (Nat.cast_nonneg γ.length)
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · exfalso
      subst h0
      have ht0 : marks.time (Fin.last 0) = 0 := by
        rw [show (Fin.last 0 : Fin 1) = 0 from rfl]; exact marks.first
      have h1 := hres γ.length ⟨marks.last_le, le_rfl⟩
      rw [ht0, hwcend, hwc0, dist_zero_right] at h1
      linarith
    · exact h0
  obtain ⟨Mf, fp, -⟩ := Geometry.exists_fine_partition
    (Geometry.walkCoordinates (sourceFrame I o) ((I.n : ℕ) : ℝ) γ) hlip g13
    (Nat.cast_nonneg γ.length)
  have hMf : 0 < Mf := by
    rcases Nat.eq_zero_or_pos Mf with h0 | h0
    · exfalso
      subst h0
      have h1 : (γ.length : ℝ) = 0 := by
        have hl := fp.last
        rw [show (Fin.last 0 : Fin 1) = 0 from rfl, fp.first] at hl
        linarith
      rw [h1, hwc0] at hwcend
      have hK0 := hfar.trans_eq (congrArg norm hwcend.symm)
      rw [norm_zero] at hK0
      linarith
    · exact h0
  exact ⟨γ, hgeo, hlen, N, marks, hN, hres, Mf, fp, hMf⟩

/-- **The first row of the source record**: a skeleton row, at most `R' N`, which the
source-scale clause bounds by the squared column count. -/
theorem phasedRecord_first_row
    (hnum : OrderedNumeric hPF hp hMoment hμ (orderedData hPF hp hMoment hμ))
    (I : Run P p (sourceSchedule hPF hp hMoment hμ t))
    (hinit : initialBounds hPF hp hMoment hμ I) (o : Fin 2)
    (γ : grid.Walk 0 (extractionTargetAt (orientEnd I.f o) I.plan.lengthPower (I.n : ℕ)))
    (ω : I.Ω) (hmet : RealizedAccess.environment I o ω ∈ metricAt hPF hp hMoment hμ I o)
    (hgeo : walkCost (RealizedAccess.environment I o ω) γ =
      passageTime (RealizedAccess.environment I o ω) 0
        (extractionTargetAt (orientEnd I.f o) I.plan.lengthPower (I.n : ℕ)))
    (hlen : (γ.length : ℝ) ≤ lengthConstant P F μ (min p 2) *
      latticeL1 (extractionTargetAt (orientEnd I.f o) I.plan.lengthPower (I.n : ℕ)))
    {Mf N : ℕ} (hMf : 0 < Mf) (hN : 0 < N)
    (cuts : Geometry.OccurrenceCuts (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      (fineAt hPF hp hMoment hμ I o).K (fineAt hPF hp hMoment hμ I o).H 0 γ.length N)
    (hres : ∀ s ∈ Set.Icc (cuts.marks.time (Fin.last N)) (γ.length : ℝ),
      dist (Geometry.walkCoordinates (sourceFrame I o) I.n γ s)
        (Geometry.walkCoordinates (sourceFrame I o) I.n γ (cuts.marks.time (Fin.last N))) <
        (fineAt hPF hp hMoment hμ I o).K)
    (fp : Geometry.FinePartition (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      (fineAt hPF hp hMoment hμ I o).ϱ 0 γ.length Mf) :
    ((((phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).row 0).natAbs : ℕ) : ℝ) ≤
      ((phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).columns : ℝ) ^ (2 : ℝ) := by
  obtain ⟨hK, -⟩ := phasedSkeleton_bounds hPF hp hMoment hμ hnum I hinit o γ ω hmet hgeo hlen
    hMf hN cuts hres fp
  have hsc : sourceScale (F := F) I o (shapeAt hPF hp hMoment hμ I o)
      (fineAt hPF hp hMoment hμ I o) := hnum.2.2.2.2.2.1 (initialRun hPF hp hMoment hμ I hinit) o
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, s18, -⟩ := hsc
  rw [phasedRecordAt_eq]
  exact (hK.row_bound _).trans s18

end Source

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords
