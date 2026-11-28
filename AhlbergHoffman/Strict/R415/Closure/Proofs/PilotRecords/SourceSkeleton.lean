/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords.SkeletonBounds
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords.Thin
public import AhlbergHoffman.Strict.R415.Closure.Defs.AccessNetwork
public import AhlbergHoffman.Strict.R415.Closure.Defs.ChoiceConstraints
public import AhlbergHoffman.Strict.R415.Closure.Defs.Choices
public import AhlbergHoffman.Strict.R415.Closure.Defs.Extraction
public import AhlbergHoffman.Strict.R415.Closure.Defs.Initial
import Mathlib.Tactic

/-! # The skeleton of the source record

The skeleton of the source record `phasedRecordAt` satisfies `PieceSkeleton.Bounds` with the
source-frame column count `sourceColumns`, `A = A' N`, `V = V' N`, `Rmax = R' N`, and has at most
`badBudget` bad pieces (`phasedSkeleton_bounds`: `skeleton_bounds_of_fine` with the source-scale
and source-geometry clauses of the numeric witness, in the metric event). The record counts built
on it are in `SourceBounds`.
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

/-- The piece skeleton of the source record. -/
abbrev phasedSkeleton (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) (o : Fin 2)
    {z : ℤ × ℤ} (γ : grid.Walk 0 z) {K H : ℝ} {N Mf : ℕ}
    (cuts : Geometry.OccurrenceCuts (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      K H 0 γ.length N)
    (fp : Geometry.FinePartition (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      (fineAt hPF hp hMoment hμ I o).ϱ 0 γ.length Mf) (ω : I.Ω) : PieceSkeleton :=
  geodesicSkeleton (RealizedAccess.environment I o ω) I.f (fineAt hPF hp hMoment hμ I o).Ub γ
    (sourceFrame I o) I.n cuts
    (markedSet cuts fp μ (fineAt hPF hp hMoment hμ I o).Uf (I.plan.g.s : ℝ)
      (1 / (I.plan.phaseSize : ℝ)) (fineAt hPF hp hMoment hμ I o).bb)
    (pieceRows cuts fp (I.plan.g.s : ℝ) (1 / (I.plan.phaseSize : ℝ))
      (fineAt hPF hp hMoment hμ I o).bb)

/-- The source record is the record of its skeleton with the density halo removed. -/
theorem phasedRecordAt_eq (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) (o : Fin 2)
    {z : ℤ × ℤ} (γ : grid.Walk 0 z) {K H : ℝ} {N Mf : ℕ}
    (cuts : Geometry.OccurrenceCuts (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      K H 0 γ.length N)
    (fp : Geometry.FinePartition (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      (fineAt hPF hp hMoment hμ I o).ϱ 0 γ.length Mf) (ω : I.Ω) :
    phasedRecordAt hPF hp hMoment hμ I o γ cuts fp ω =
      (phasedSkeleton hPF hp hMoment hμ I o γ cuts fp ω).toRecord (sourceColumns I.plan o I.n)
        (Geometry.densityHalo (phasedSkeleton hPF hp hMoment hμ I o γ cuts fp ω).m
          (phasedSkeleton hPF hp hMoment hμ I o γ cuts fp ω).bad (fineAt hPF hp hMoment hμ I o).θh)
        ((phasedSkeleton hPF hp hMoment hμ I o γ cuts fp ω).cleanSet (sourceColumns I.plan o I.n)
          (Geometry.densityHalo (phasedSkeleton hPF hp hMoment hμ I o γ cuts fp ω).m
            (phasedSkeleton hPF hp hMoment hμ I o γ cuts fp ω).bad
            (fineAt hPF hp hMoment hμ I o).θh)) I.β
        (fun i row => phasedRowDatum hPF hp hMoment hμ I o (γ.getVert (cutVisit cuts i)) row ω)
        (fun i => referenceDatum hPF hp hMoment hμ I o (γ.getVert (cutVisit cuts i)) ω)
        (fun i => savingAt hPF hp hMoment hμ I o (γ.getVert (cutVisit cuts i)) ω)
        (fun i => errorAt hPF hp hMoment hμ I o (γ.getVert (cutVisit cuts i)) ω) := rfl

/-- The witness's column count is the target column in the source frame. -/
theorem sourceColumns_eq_floor (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) (o : Fin 2) :
    sourceColumns I.plan o I.n =
      (⌊sourceFrame I o ((1 / ((I.n : ℕ) : ℝ)) •
        toPlane (extractionTargetAt (orientEnd I.f o) I.plan.lengthPower I.n)) 0 + 1 / 2⌋).toNat := by
  rw [sourceFrame_apply]
  rfl

/-- The row scale of the record is the witness's `σ`. -/
theorem fineAt_σ (hnum : OrderedNumeric hPF hp hMoment hμ (orderedData hPF hp hMoment hμ))
    (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) (o : Fin 2) :
    (fineAt hPF hp hMoment hμ I o).σ = 1 / (I.plan.phaseSize : ℝ) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h10, -⟩ := hnum
  exact h10 I.f I.request o

/-- **The skeleton bounds of the source record** in the metric event: every clause of
`PieceSkeleton.Bounds` with the source-frame column count and `A' N`, `V' N`, `R' N`, and at most
`badBudget` bad pieces. -/
theorem phasedSkeleton_bounds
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
    (phasedSkeleton hPF hp hMoment hμ I o γ cuts fp ω).Bounds (sourceColumns I.plan o I.n)
      I.plan.q (⌈2 * (fineAt hPF hp hMoment hμ I o).K⌉₊ + 1) (I.n : ℕ)
      ((((I.n : ℕ) : ℝ) ^ Geometry.extractionChi (min p 2) + 2 * muMax μ) / ((I.n : ℕ) : ℝ))
      (min ((fineAt hPF hp hMoment hμ I o).c₁ / 2) 1)
      (latticeL1 (extractionTargetAt (orientEnd I.f o) I.plan.lengthPower (I.n : ℕ)) ^
          Geometry.extractionChi (min p 2) + (fineAt hPF hp hMoment hμ I o).B +
        2 * (((I.n : ℕ) : ℝ) ^ Geometry.extractionChi (min p 2) + 2 * muMax μ))
      ((fineAt hPF hp hMoment hμ I o).A' * I.N) ((fineAt hPF hp hMoment hμ I o).V' * I.N)
      ((fineAt hPF hp hMoment hμ I o).R' * I.N) ∧
    ((phasedSkeleton hPF hp hMoment hμ I o γ cuts fp ω).bad.card : ℝ) ≤
      badBudget μ (orientedFrame I.plan.g o) ((I.n : ℕ) : ℝ) (Geometry.extractionChi (min p 2))
        (lengthConstant P F μ (min p 2))
        (latticeL1 (extractionTargetAt (orientEnd I.f o) I.plan.lengthPower (I.n : ℕ)))
        (fineAt hPF hp hMoment hμ I o).B (fineAt hPF hp hMoment hμ I o).K
        (fineAt hPF hp hMoment hμ I o).c₁ := by
  obtain ⟨-, hsingle, hall⟩ := hmet
  have hσeq := fineAt_σ hPF hp hMoment hμ hnum I o
  have hg := sourceGeometry_run hPF hp hMoment hμ hnum I o
  obtain ⟨-, -, -, -, -, -, g7, -, -, -, -, -, g13, g14, g15, g16, g17, -, -, -, -, -, -, -, g25,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, g42, g43, -, g45, g46, g47, -, g49, g50, g51, g52,
    g53, g54, g55, g56, -⟩ := hg
  have hsc : sourceScale (F := F) I o (shapeAt hPF hp hMoment hμ I o)
      (fineAt hPF hp hMoment hμ I o) := hnum.2.2.2.2.2.1 (initialRun hPF hp hMoment hμ I hinit) o
  obtain ⟨s1, s2, s3, s4, -, -, s7, s8, s9, s10, s11, s12, s13, s14, -⟩ := hsc
  have hframe : sourceFrame I o = orientedFrame I.plan.g o :=
    ContinuousLinearEquiv.ext (funext (sourceFrame_apply I o))
  rw [← hframe] at g43 g45 g46 g53 g54 s10 s11 s12 s13 s14
  rw [hσeq] at g14 g15 s11 s12 s13
  have hNsc : (0 : ℝ) < I.N := by exact_mod_cast (Nat.lt_of_lt_of_le zero_lt_one I.N_pos)
  have h := skeleton_bounds_of_fine (RealizedAccess.environment I o ω) I.f γ hgeo
    (sourceFrame I o) I.n.pos hN hMf cuts fp g42 hres hlen s2 g45 hall hsingle s1 g7 g43 s3 s4
    g47 s14 hNsc g13 g49 g50 g51 g52 g25 g14 g15 g53 g54 g17 g55 g16 g56 s7 s8 s9 s10 g46
    s11 s12 s13
  rw [sourceColumns_eq_floor hPF hp hMoment hμ I o, ← hframe]
  exact h

end Source

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords
