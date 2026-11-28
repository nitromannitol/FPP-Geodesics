/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Extraction.Cuts
public import AhlbergHoffman.Strict.R415.Closure.Defs.PhasedPieceLinks

@[expose] public noncomputable section
open MeasureTheory Set Finset
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes Recipes.Access Extraction
variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞)
  (hAtom : F {weightEssInf F} < (1/2 : ℝ≥0∞)) (hμ : IsShapeNorm P μ)
  {t : ThresholdFamily (orderedData hPF hp hMoment hμ).schedule.constants}

/-- Assemble the three geometric clauses of the
selected cuts. -/
def cutsAt (I : Run P p (sourceSchedule hPF hp hMoment hμ t))
    (hdiv : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ))
    (hfine : 100*(1+‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖) ≤ (I.n : ℝ))
    (o : Fin 2) {z : ℤ × ℤ} (γ : grid.Walk 0 z) {Mf N : ℕ}
    (fp : Geometry.FinePartition (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      (fineAt hPF hp hMoment hμ I o).ϱ 0 γ.length Mf)
    (marks : Geometry.ExitChain (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      (fineAt hPF hp hMoment hμ I o).K 0 γ.length N)
    (ω : I.Ω) (hω : ω ∈ regular hPF hp hMoment hμ I) :
    Geometry.OccurrenceCuts (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      (fineAt hPF hp hMoment hμ I o).K (fineAt hPF hp hMoment hμ I o).H 0 γ.length N where
  marks := marks
  cut := selectedCut hPF hp hMoment hμ I o (candidatesAt hPF hp hMoment hμ I) γ
    (fineAt hPF hp hMoment hμ I o) fp marks ω
  after := selected_cut_after hPF hp hMoment hAtom hμ I hdiv hfine o γ fp marks ω hω
  before := selected_cut_before hPF hp hMoment hAtom hμ I hdiv hfine o γ fp marks ω hω
  terminal := selected_cut_terminal hPF hp hMoment hAtom hμ I hdiv hfine o γ fp marks ω hω

/-- The cell of an actual vertex in this template's coordinates. -/
def vertexCell (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) (o : Fin 2)
    (x : ℤ × ℤ) : ℤ × ℤ :=
  let u := sourceFrame I o ((1/(I.n : ℝ)) • toPlane x)
  (⌊u 0⌋,⌊u 1⌋)

/-- First choose the allowed contact label and occurrence at the cut.
This is deterministic data; measurability of a path selected after the environment
is observed is never required. -/
def contactDatum (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) (o : Fin 2)
    (x : ℤ × ℤ) (ω : I.Ω) : RoadLabel × ℤ :=
  if h : ∃ q : RoadLabel × ℤ, q.1 ∈ nearLabels 4 (vertexCell hPF hp hMoment hμ I o x) ∧
      (RealizedAccess.road I o q.1 ω).1.1 q.2 = x ∧
      |(RealizedAccess.road I o q.1 ω).1.2 q.2-
        RealizedAccess.centerLevel I o q.1 (vertexCell hPF hp hMoment hμ I o x) ω| ≤ 2 then
    Classical.choose h else (⟨0,0⟩,0)

/-- The reference datum at a cut on either road family, in its own world. -/
def referenceDatum (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) (o : Fin 2)
    (x : ℤ × ℤ) (ω : I.Ω) : ℝ :=
  let q := contactDatum hPF hp hMoment hμ I o x ω
  RealizedAccess.gauge hPF hp hMoment hμ I o q.1 ω q.2

/-- The phased row datum is transported from the canonical row center to the actual
cut occurrence. Rows outside the finite allowed window use the reference
datum. -/
def phasedRowDatum (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) (o : Fin 2)
    (x : ℤ × ℤ) (row : ℤ) (ω : I.Ω) : ℝ :=
  let u := sourceFrame I o ((1/(I.n : ℝ)) • toPlane x)
  let j := ⌊u 0+1/2⌋
  let w := RealizedAccess.world o
  let c := Links.center I w j ((row : ℝ)/I.plan.phaseSize) ω
  if h : (∃ k : ℤ, (Links.wall I w j ω).1.1 k = x) ∧
      |(Links.wall I w j ω).1.2 c - RealizedAccess.centerLevel I o ⟨1,j⟩
        (vertexCell hPF hp hMoment hμ I o x) ω| ≤ (designAt hPF hp hMoment hμ I o).window then
    phasedEffectiveGauge hPF hp hMoment hμ I w j
      ((row : ℝ)/I.plan.phaseSize) ω ((Classical.choose h.1 : ℤ) : ℝ)
  else referenceDatum hPF hp hMoment hμ I o x ω

/-- Maximum over the actual finite test inventory at this center, used
only after the record has chosen its endpoint data. -/
def savingAt (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) (o : Fin 2)
    (x : ℤ × ℤ) (ω : I.Ω) : ℝ≥0 :=
  Finset.univ.sup fun j => RealizedAccess.reward hPF hp hMoment hμ
    (designAt hPF hp hMoment hμ I o) I o
    (siteOf (sourceFrame I o ((1/(I.n : ℝ)) • toPlane x))) j ω

/-- Local sum covering the two endpoint cut errors. -/
def errorAt (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) (o : Fin 2)
    (x : ℤ × ℤ) : I.Ω → ℝ≥0 :=
  RealizedAccess.error hPF hp hMoment hμ (designAt hPF hp hMoment hμ I o) I o
    (siteOf (sourceFrame I o ((1/(I.n : ℝ)) • toPlane x)))

/-- The phased record is the skeleton/halo/clean-piece record,
with the cuts in the (A,B) frame and the actual row/reference data. No property
of the record is part of this definition.
Its column count is the target column in the record's own (sheared) frame,
`sourceColumns I.plan o I.n`, the frame of the skeleton's cut columns, of the wall index of
`phasedRowDatum` and of the numeric witness.
The column count in the plan frame is smaller by about `s²N/(1−s²)`. -/
def phasedRecordAt (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) (o : Fin 2)
    {z : ℤ × ℤ} (γ : grid.Walk 0 z) {K H : ℝ} {N Mf : ℕ}
    (cuts : Geometry.OccurrenceCuts (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      K H 0 γ.length N)
    (fp : Geometry.FinePartition (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      (fineAt hPF hp hMoment hμ I o).ϱ 0 γ.length Mf) (ω : I.Ω) : Record :=
  let ch := fineAt hPF hp hMoment hμ I o
  let M := markedSet cuts fp μ ch.Uf (I.plan.g.s : ℝ) (1/(I.plan.phaseSize : ℝ)) ch.bb
  let rows := pieceRows cuts fp (I.plan.g.s : ℝ) (1/(I.plan.phaseSize : ℝ)) ch.bb
  let sk := geodesicSkeleton (RealizedAccess.environment I o ω) I.f ch.Ub γ
    (sourceFrame I o) I.n cuts M rows
  let R := Geometry.densityHalo sk.m sk.bad ch.θh
  let cols := sourceColumns I.plan o I.n
  let G := sk.cleanSet cols R
  sk.toRecord cols R G I.β
    (fun i row => phasedRowDatum hPF hp hMoment hμ I o (γ.getVert (cutVisit cuts i)) row ω)
    (fun i => referenceDatum hPF hp hMoment hμ I o (γ.getVert (cutVisit cuts i)) ω)
    (fun i => savingAt hPF hp hMoment hμ I o (γ.getVert (cutVisit cuts i)) ω)
    (fun i => errorAt hPF hp hMoment hμ I o (γ.getVert (cutVisit cuts i)) ω)

/-- The chronological centers of every retained original piece, before
selecting its test type. -/
def retainedSitesAt (I : Run P p (sourceSchedule hPF hp hMoment hμ t)) (o : Fin 2)
    {z : ℤ × ℤ} (γ : grid.Walk 0 z) {K H : ℝ} {N : ℕ}
    (cuts : Geometry.OccurrenceCuts (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      K H 0 γ.length N) (_ω : I.Ω) : List Site :=
  let ch := fineAt hPF hp hMoment hμ I o
  let B := (range (N-1)).filter fun i => IsBadPiece ch.Ub I.f.h I.n γ
    (cutVisit cuts i) (cutVisit cuts (i+1))
  let R := Geometry.densityHalo (N-1) B ch.θh
  (((range (N-1)) \ R).sort (· ≤ ·)).map fun i =>
    siteOf (sourceFrame I o ((1/(I.n : ℝ)) • toPlane (γ.getVert (cutVisit cuts i))))

end AhlbergHoffman.Strict.R415.Closure
