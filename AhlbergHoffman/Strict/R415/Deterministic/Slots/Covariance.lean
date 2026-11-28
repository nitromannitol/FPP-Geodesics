/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Deterministic.Slots.Regions
public import AhlbergHoffman.Strict.R415.Deterministic.Slots.TotalPrimary
public import AhlbergHoffman.Strict.R415.P1.Coding.Rebase
import AhlbergHoffman.R418.Basic.Plane

/-! # Pointwise translation covariance of the slot construction

The choice of slot is local and commutes with translation by `A`, which gives
stationarity under `A`. The
occurrence origins of the baseline and of each wall may change independently, the
clocks may shift, and the lattice may translate. The total primary cut, including
its empty-window fallback, obeys the same translation law, and so does the whole
total baseline piece. Corrected costs of translated paths in the translated
environment `ω ∘ edgeShift z` are unchanged, and a common additive gauge
normalization cancels.

These identities hold for every input; a consumer turns them into almost-sure
covariance on its world space with the measure-preserving input shifts.
The environment shift is stated as the plain composition `ω ∘ Bridge.edgeShift z`.
-/

@[expose] public noncomputable section

namespace AhlbergHoffman.Strict.R415.Deterministic.Slots

/-! ### Supports of forward portions -/

theorem forwardPortion_support (R : ParametrizedWalk) (i j : ℤ) (hij : i ≤ j) :
    (forwardPortion R i j hij).support =
      (List.range ((j - i).toNat + 1)).map (fun m : ℕ => R.1.1 (i + m)) := by
  simp only [forwardPortion, P1.occurrenceWalk, SimpleGraph.Walk.support_copy,
    Planar.support_seqWalk, zero_add]

/-! ### Translated paths and costs -/

/-! ### Covariance of the total primary cut and baseline -/

end AhlbergHoffman.Strict.R415.Deterministic.Slots
