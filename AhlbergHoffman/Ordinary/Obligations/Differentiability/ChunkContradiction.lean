/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Core.Crossing
public import AhlbergHoffman.Ordinary.Core.Law
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Strict.MI.BK.Config
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.ChunkContradictionAux

/-!
# Disjoint witnesses exclude a corner at one scale

Source: Part I, Section 6 ((6.1), pieces, marked witnesses, itineraries, Borel-Cantelli, contradiction with the shape theorem).
-/

public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary

/-- **Disjoint witnesses exclude a corner at one scale** (Part I, Section 6). For i.i.d. weights (atoms allowed) and a
shape norm `μ`: if the scale conditions `R413.ChunkHyp` hold at `(L, s)` and every block event has probability at most
`q ≤ 392^{-16}`, we reach a contradiction. -/
theorem false_of_chunkHyp_of_isIIDWeights {P : Measure Config} [IsProbabilityMeasure P] {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hP : IsIIDWeights P F) {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {b aL aR : ℝ}
    {L s : ℕ} {η K : ℝ} (H : R413.ChunkHyp (μ.1 (R413.dirVec b)) aL aR b L s η K) {q : ℝ≥0∞}
    (hq0 : q ≤ (((1 / 392 : ℝ≥0) ^ 16 : ℝ≥0) : ℝ≥0∞))
    (hq : ∀ p : ℤ × ℤ, P (R413.pathEvent (R413.famBlock (μ.1 (R413.dirVec b)) aL aR b L s η K p)) ≤ q) :
    False := by
  exact ChunkContradictionAux.false_of_chunkHyp hP hμ H hq0 hq

end AhlbergHoffman.Ordinary
