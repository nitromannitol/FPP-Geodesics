/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import AhlbergHoffman.Statements.Config

/-!
# A2 (ii): a moment of order `2 + ε`

A2 statement-surface definition. Source: AH-tex 385 (`E[ω_e^{2+ε}] < ∞` for some `ε > 0`);
A2-tex 90. See `docs/A2-SHAPE-SURFACE.md`.

One `ε` serves every edge. Under translation and lattice symmetry all edges have the same law, so
this equals the reading "for every `e` some `ε`".
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

/-- **A2 (ii)**: for some `ε > 0`, every edge weight has a finite moment of order `2 + ε`. -/
def HasMomentTwoPlus (P : Measure Config) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ e : Edge, ∫⁻ ω, (ω e : ℝ≥0∞) ^ (2 + ε) ∂P < ∞

end AhlbergHoffman.A2
