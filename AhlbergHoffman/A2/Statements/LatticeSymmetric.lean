/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import AhlbergHoffman.A2.Statements.LatticeSymmetry

/-!
# A2 (i): the lattice symmetries

A2 statement-surface definition. Source: AH-tex 384 ("$\P$ has all the symmetries of $\Z^2$");
A2-tex 89 ("invariant under all lattice symmetries of $\Z^2$ (reflections and quarter-turn
rotations)"). See `docs/A2-SHAPE-SURFACE.md`.

`P` is invariant under the configuration maps of the quarter turn and of the reflection. These two
generate the eight symmetries of `ℤ²` fixing `0`; with translation invariance (part of
`IsTranslationErgodic`) they give invariance under every automorphism of the grid.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

/-- **A2 (i)**: `P` is invariant under the quarter turn and the reflection of `ℤ²`. -/
def IsLatticeSymmetric (P : Measure Config) : Prop :=
  MeasurePreserving rotateConfig P P ∧ MeasurePreserving reflectConfig P P

end AhlbergHoffman.A2
