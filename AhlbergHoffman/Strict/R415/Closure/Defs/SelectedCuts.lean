/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.Choices

@[expose] public noncomputable section
open MeasureTheory Set Finset
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes Recipes.Access Extraction
variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-- The last boundary hit preceding a preliminary exit mark; defaults use
sSup of the same set when the geometric hypotheses fail. -/
def terminalStart {z : ℤ × ℤ} (I : Run P p S) (o : Fin 2) (γ : grid.Walk 0 z)
    (H a b : ℝ) : ℝ :=
  sSup {t | t ∈ Icc a b ∧ dist (Geometry.walkCoordinates (sourceFrame I o) I.n γ t)
    (Geometry.walkCoordinates (sourceFrame I o) I.n γ b) = H}

/-- The terminal fine test includes intervals meeting either endpoint of
the arc. It is made before minimizing the joint objective. -/
def terminalGood {z : ℤ × ℤ} (I : Run P p S) (o : Fin 2) (γ : grid.Walk 0 z)
    (ch : ExtractionChoices) {M : ℕ}
    (fp : Geometry.FinePartition (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      ch.ϱ 0 γ.length M) (a b : ℝ) : Prop :=
  ∀ j : Fin M, fp.time j.castSucc ≤ b →
    terminalStart I o γ ch.H a b ≤ fp.time j.succ →
    (μ.1 (fineIncrement fp j))⁻¹ • fineIncrement fp j ∈ ch.Uf

/-- The actual candidate visits in the terminal ball. Successful terminal
tests use only canonical B-walls; failed tests use both road families. -/
def cutCandidates {z : ℤ × ℤ} (I : Run P p S) (o : Fin 2) (_m : ℕ)
    (γ : grid.Walk 0 z) (ch : ExtractionChoices) {M : ℕ}
    (fp : Geometry.FinePartition (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      ch.ϱ 0 γ.length M) (a b : ℝ) (ω : I.Ω) : Finset ℕ :=
  (range (γ.length+1)).filter fun k =>
    a < (k : ℝ) ∧ (k : ℝ) ≤ b ∧ terminalStart I o γ ch.H a b ≤ (k : ℝ) ∧
    (let x := sourceFrame I o ((1/(I.n : ℝ)) • toPlane (γ.getVert k))
     let c : ℤ × ℤ := (⌊x 0⌋,⌊x 1⌋)
     ∃ l ∈ nearLabels 4 c, (terminalGood I o γ ch fp a b → l.family = 1) ∧
       ∃ u : ℤ, (RealizedAccess.road I o l ω).1.1 u = γ.getVert k ∧
         |(RealizedAccess.road I o l ω).1.2 u-RealizedAccess.centerLevel I o l c ω| ≤ 2)

/-- The chronological first minimizer of the single objective over the
path's actual candidate visits. A failed candidate search returns zero. -/
def selectedVisit {z : ℤ × ℤ} (I : Run P p S) (o : Fin 2) (m : ℕ)
    (γ : grid.Walk 0 z) (ch : ExtractionChoices) {M : ℕ}
    (fp : Geometry.FinePartition (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      ch.ϱ 0 γ.length M) (a b : ℝ) (ω : I.Ω) : ℕ :=
  let D := sourceDesign p I.plan.g o I.plan.H m
  let obj := fun k =>
    let x := sourceFrame I o ((1/(I.n : ℝ)) • toPlane (γ.getVert k))
    RealizedAccess.objective hPF hp hMoment hμ D I o (⌊x 0⌋,⌊x 1⌋) ω
  if h : ∃ k ∈ cutCandidates I o m γ ch fp a b ω,
      ∀ j ∈ cutCandidates I o m γ ch fp a b ω, obj k ≤ obj j then
    Nat.find h else 0

/-- Raw integer cuts at each actual preliminary mark. The three geometric
proof fields of `OccurrenceCuts` are proof fields, not assumed data. -/
def selectedCut {z : ℤ × ℤ} (I : Run P p S) (o : Fin 2) (m : ℕ)
    (γ : grid.Walk 0 z) (ch : ExtractionChoices) {M N : ℕ}
    (fp : Geometry.FinePartition (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      ch.ϱ 0 γ.length M)
    (marks : Geometry.ExitChain (Geometry.walkCoordinates (sourceFrame I o) I.n γ)
      ch.K 0 γ.length N) (ω : I.Ω) (i : Fin N) : ℤ :=
  selectedVisit hPF hp hMoment hμ I o m γ ch fp (marks.time i.castSucc) (marks.time i.succ) ω

end AhlbergHoffman.Strict.R415.Closure
