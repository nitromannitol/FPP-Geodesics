/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords.SourceSkeleton
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords.SkeletonBounds
public import AhlbergHoffman.Strict.R415.Closure.Defs.AccessNetwork
public import AhlbergHoffman.Strict.R415.Closure.Defs.ChoiceConstraints
public import AhlbergHoffman.Strict.R415.Closure.Defs.Choices
public import AhlbergHoffman.Strict.R415.Closure.Defs.Extraction
public import AhlbergHoffman.Strict.R415.Closure.Defs.Initial
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords.CostSum
import Mathlib.Tactic

/-! # The record counts of the source record

The skeleton of the source record `phasedRecordAt` satisfies `PieceSkeleton.Bounds` with the
source-frame column count `sourceColumns`, `A = A' N`, `V = V' N`, `Rmax = R' N`, and has at most
`badBudget` bad pieces (`phasedSkeleton_bounds`: `skeleton_bounds_of_fine` with the source-scale
and source-geometry clauses of the numeric witness, in the metric event). The counts of the
record follow: its omitted columns, its row variation, its links and its
irregular pieces, each against the corresponding source-scale clause.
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

/-- **The omitted columns of the source record**: at most
`(1+q) Cj (2 + A' N + 3 badBudget/θ)`, which the source-scale clause bounds by `η` times the
column count. -/
theorem phasedRecord_omitted_card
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
    ((phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).omitted.card : ℝ) ≤
      (fineAt hPF hp hMoment hμ I o).η *
        ((phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).columns : ℝ) := by
  obtain ⟨hK, hbad⟩ := phasedSkeleton_bounds hPF hp hMoment hμ hnum I hinit o γ ω hmet hgeo hlen
    hMf hN cuts hres fp
  obtain ⟨-, -, -, -, -, -, -, g8, -⟩ := sourceGeometry_run hPF hp hMoment hμ hnum I o
  have hsc : sourceScale (F := F) I o (shapeAt hPF hp hMoment hμ I o)
      (fineAt hPF hp hMoment hμ I o) := hnum.2.2.2.2.2.1 (initialRun hPF hp hMoment hμ I hinit) o
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, s16, -⟩ := hsc
  rw [phasedRecordAt_eq]
  exact (toRecord_omitted_le _ hK g8 hbad _ _ _ _ _).trans s16

/-- **The row variation of the source record**: at most the skeleton's row variation
`V' N`, which the source-scale clause bounds by `δ` times the column count. -/
theorem phasedRecord_row_variation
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
    ((P4.rowVariation (phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).columns
        (phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).row : ℕ) : ℝ) ≤
      (fineAt hPF hp hMoment hμ I o).δ *
        ((phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).columns : ℝ) := by
  obtain ⟨hK, -⟩ := phasedSkeleton_bounds hPF hp hMoment hμ hnum I hinit o γ ω hmet hgeo hlen
    hMf hN cuts hres fp
  have hsc : sourceScale (F := F) I o (shapeAt hPF hp hMoment hμ I o)
      (fineAt hPF hp hMoment hμ I o) := hnum.2.2.2.2.2.1 (initialRun hPF hp hMoment hμ I hinit) o
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, s17, -⟩ := hsc
  rw [phasedRecordAt_eq]
  set K := phasedSkeleton hPF hp hMoment hμ I o γ cuts fp ω
  have h1 := K.rowVariation_le (K.cleanSet (sourceColumns I.plan o I.n)
    (Geometry.densityHalo K.m K.bad (fineAt hPF hp hMoment hμ I o).θh)) (sourceColumns I.plan o I.n)
  have h2 : ((P4.rowVariation (sourceColumns I.plan o I.n) fun c => K.row (K.lastClean
      (K.cleanSet (sourceColumns I.plan o I.n)
        (Geometry.densityHalo K.m K.bad (fineAt hPF hp hMoment hμ I o).θh)) c) : ℕ) : ℝ) ≤
      ((∑ i ∈ range (K.m - 1), |K.row (i + 1) - K.row i| : ℤ) : ℝ) := by
    exact_mod_cast h1
  exact h2.trans (hK.row_variation.trans s17)

/-- The template environment of orientation `o` lies in the metric event of `o` on the cut event:
the template `o` has orientation `o` since there are at least two templates. -/
theorem environment_mem_metricAt_of_numeric
    (hnum : OrderedNumeric hPF hp hMoment hμ (orderedData hPF hp hMoment hμ))
    (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) {ω : I.Ω}
    (hω : ω ∈ cutAt hPF hp hMoment hμ I) (o : Fin 2) :
    RealizedAccess.environment I o ω ∈ metricAt hPF hp hMoment hμ I o := by
  have hlinks : 2 ≤ (I.plan.links : ℕ) := (hnum.2.2.1 I.f I.request).2.2
  have ho := o.isLt
  exact environment_mem_metricAt hPF hp hMoment hμ I hω o ⟨o.val, by omega⟩
    (Fin.ext (Nat.mod_eq_of_lt o.isLt))

/-- **The link count of the source record**: the record keeps all but at most
`(1+q) Cj (2 + A' N + 3 badBudget/θ)` of its columns, which the source-scale clause bounds below by
`c N`. -/
theorem phasedRecord_link_count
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
    I.plan.c * (I.N : ℝ) ≤ ((phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).columns : ℝ) -
      ((phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).omitted.card : ℝ) := by
  obtain ⟨hK, hbad⟩ := phasedSkeleton_bounds hPF hp hMoment hμ hnum I hinit o γ ω hmet hgeo hlen
    hMf hN cuts hres fp
  obtain ⟨-, -, -, -, -, -, -, g8, -⟩ := sourceGeometry_run hPF hp hMoment hμ hnum I o
  have hsc : sourceScale (F := F) I o (shapeAt hPF hp hMoment hμ I o)
      (fineAt hPF hp hMoment hμ I o) := hnum.2.2.2.2.2.1 (initialRun hPF hp hMoment hμ I hinit) o
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, s19, -⟩ := hsc
  rw [phasedRecordAt_eq]
  exact s19.trans (sub_le_sub_left (toRecord_omitted_le _ hK g8 hbad _ _ _ _ _) _)

/-- **The irregular pieces of the source record**: the marked pieces, the halo and the
rejected unit pieces, at most `3 badBudget/θ + A' N + Cj (2 + A' N + 3 badBudget/θ)`, which the
source-scale clause bounds by `a₀ N`. -/
theorem phasedRecord_irregular_card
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
    ((Finset.univ \ (phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω).regular).card : ℝ) ≤
      I.plan.a₀ * (I.N : ℝ) := by
  obtain ⟨hK, hbad⟩ := phasedSkeleton_bounds hPF hp hMoment hμ hnum I hinit o γ ω hmet hgeo hlen
    hMf hN cuts hres fp
  obtain ⟨-, -, -, -, -, -, -, g8, -⟩ := sourceGeometry_run hPF hp hMoment hμ hnum I o
  have hsc : sourceScale (F := F) I o (shapeAt hPF hp hMoment hμ I o)
      (fineAt hPF hp hMoment hμ I o) := hnum.2.2.2.2.2.1 (initialRun hPF hp hMoment hμ I hinit) o
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, s15, -⟩ := hsc
  rw [phasedRecordAt_eq]
  exact (toRecord_irregular_le _ hK g8 hbad _ _ _ _ _).trans s15

end Source

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords
