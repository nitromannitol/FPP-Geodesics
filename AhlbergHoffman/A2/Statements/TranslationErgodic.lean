/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import AhlbergHoffman.A2.Statements.LatticeShift

/-!
# Translation invariance and full-group ergodicity

A2 statement-surface definitions (D3). Source: AH-tex 375 ("a shift invariant probability
measure") and 382 ("$\P$ is ergodic with respect to translations of $\Z^2$"); A2-tex 87 and 115
(ergodicity for the full group $\Z^2$ only; individual shifts are not assumed ergodic). See
`docs/A2-SHAPE-SURFACE.md`.

`IsTranslationErgodic P` asks that every shift `θ_z` preserve `P` and that every measurable set
invariant under every `θ_z` have probability `0` or `1`. No single shift is assumed ergodic.
Invariance of the set is exact (`θ_z ⁻¹' s = s`); for the countable group `ℤ²` this is equivalent
to the version with almost invariant sets.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

/-- `P` is invariant under every lattice shift `θ_z`. -/
def IsTranslationInvariant (P : Measure Config) : Prop :=
  ∀ z : ℤ × ℤ, MeasurePreserving (latticeShift z) P P

/-- **Full-group ergodicity** (D3): `P` is invariant under every `θ_z`, and every measurable set
invariant under every `θ_z` has probability `0` or `1`. -/
def IsTranslationErgodic (P : Measure Config) : Prop :=
  IsTranslationInvariant P ∧
    ∀ s : Set Config, MeasurableSet s → (∀ z : ℤ × ℤ, latticeShift z ⁻¹' s = s) → P s = 0 ∨ P s = 1

end AhlbergHoffman.A2
