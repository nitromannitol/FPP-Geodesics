/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.Extraction
import Mathlib.Tactic

/-! # The columns and rows of the source record

The source record is the skeleton record `PieceSkeleton.toRecord` on the clean pieces of its own
halo. Its chronological link list crosses strictly increasing columns below `J`, each link sits at
the row of the last clean piece starting at or before its column, and the omitted columns are the
columns below `J` that carry no link. These are properties of every skeleton record on its clean
set.
-/

@[expose] public noncomputable section

open MeasureTheory Set Finset
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Extraction

section Skeleton

variable (K : PieceSkeleton) (J : ℕ) (R : Finset ℕ) (β : ℝ) (ghat : ℕ → ℤ → ℝ) (gref : ℕ → ℝ)
  (Y E : ℕ → ℝ)

/-- The columns of a skeleton record's link list increase strictly. -/
theorem toRecord_columns_increasing :
    ((K.toRecord J R (K.cleanSet J R) β ghat gref Y E).allLinks.map Prod.fst).Pairwise
      (· < ·) :=
  K.columns_pairwise (J := J) (R := R)

/-- The columns of a skeleton record's link list are the non-omitted columns. -/
theorem toRecord_columns_eq :
    ((K.toRecord J R (K.cleanSet J R) β ghat gref Y E).allLinks.map Prod.fst).toFinset =
      range (K.toRecord J R (K.cleanSet J R) β ghat gref Y E).columns \
        (K.toRecord J R (K.cleanSet J R) β ghat gref Y E).omitted := by
  have hsubJ : ((K.allLinks (K.cleanSet J R)).map Prod.fst).toFinset ⊆ range J := fun x hx =>
    mem_range.2 (K.columns_lt_J (List.mem_toFinset.1 hx))
  change ((K.allLinks (K.cleanSet J R)).map Prod.fst).toFinset =
    range J \ (range J \ ((K.allLinks (K.cleanSet J R)).map Prod.fst).toFinset)
  rw [Finset.sdiff_sdiff_eq_self hsubJ]

/-- Every link of a skeleton record sits at the record's row of its column. -/
theorem toRecord_rows_eq :
    ∀ l ∈ (K.toRecord J R (K.cleanSet J R) β ghat gref Y E).allLinks,
      l.2 = (K.toRecord J R (K.cleanSet J R) β ghat gref Y E).row l.1 := fun _ hl =>
  K.rows_of_mem (J := J) (R := R) hl

/-- The omitted columns of a skeleton record lie below `J`. -/
theorem toRecord_omitted_subset :
    (K.toRecord J R (K.cleanSet J R) β ghat gref Y E).omitted ⊆
      range (K.toRecord J R (K.cleanSet J R) β ghat gref Y E).columns :=
  sdiff_subset

end Skeleton

section Source

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)
  {t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants}
  (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) (o : Fin 2)
  {z : ℤ × ℤ} (γ : grid.Walk 0 z) {K H : ℝ} {N Mf : ℕ}
  (cuts : Geometry.OccurrenceCuts (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
    K H 0 γ.length N)
  (fp : Geometry.FinePartition (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
    (fineAt hPF hp hMoment hμ I o).ϱ 0 γ.length Mf) (ω : I.Ω)

/-- **The columns of the source record's link list increase strictly.** -/
theorem phasedRecord_columns_increasing :
    ((phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).allLinks.map Prod.fst).Pairwise
      (· < ·) := by
  unfold phasedRecordAt
  exact toRecord_columns_increasing _ _ _ _ _ _ _ _

/-- **The columns of the source record's link list are its non-omitted columns.** -/
theorem phasedRecord_columns_eq :
    ((phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).allLinks.map Prod.fst).toFinset =
      range (phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).columns \
        (phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).omitted := by
  unfold phasedRecordAt
  exact toRecord_columns_eq _ _ _ _ _ _ _ _

/-- **Every link of the source record sits at the record's row of its column.** -/
theorem phasedRecord_rows_eq :
    ∀ l ∈ (phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).allLinks,
      l.2 = (phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).row l.1 := by
  unfold phasedRecordAt
  exact toRecord_rows_eq _ _ _ _ _ _ _ _

/-- **The omitted columns of the source record lie below its column count.** -/
theorem phasedRecord_omitted_subset :
    (phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).omitted ⊆
      range (phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).columns := by
  unfold phasedRecordAt
  exact toRecord_omitted_subset _ _ _ _ _ _ _ _

end Source

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords
