/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Basic.Extension
public import AhlbergHoffman.A2.Shape.Basic

/-!
# Stationary extensions of the weights

A *stationary extension* is a probability law on `Ω × 𝓜` (`𝓜` Polish) invariant under joint
`ℤ²`-shifts whose `Ω`-marginal is `P`.

This reuses the A1 development's notion `R418.IsStationaryExtension P Q τ π` (in `R418/Basic/Extension.lean`):
a space `(Ω', Q)` with an action `τ` of
`ℤ²` by `Q`-preserving maps and a measure-preserving factor map `π : Ω' → Config` with
`π (τ z w) = θ_z (π w)` (`R418.envAct = Shape.shift = latticeShift`, `A2.latticeShift_eq_shift`). A law on
`Config × 𝓜` invariant under the joint shifts with weight marginal `P` is such an extension (`π = fst`);
conversely an extension gives the law of `(π w, w)`. Statements that need a Polish or standard Borel
mark space say so explicitly.

Proved here: the environment is a stationary extension of itself under translation invariance
(`isStationaryExtension_self_of_translationInvariant`).
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2

/-- Under translation invariance, `(Config, P, θ, id)` is a stationary extension of `P` (the extension
used for environmental objects). -/
theorem isStationaryExtension_self_of_translationInvariant {P : Measure Config}
    (hP : IsTranslationInvariant P) : R418.IsStationaryExtension P P R418.envAct id where
  measurePreserving_act z := hP.measurePreserving_shift z
  act_zero ω := Shape.shift_zero ω
  act_add z w ω := by
    show Shape.shift (z + w) ω = Shape.shift z (Shape.shift w ω)
    rw [Shape.shift_shift, add_comm]
  measurePreserving_factor := MeasurePreserving.id P
  factor_act _ _ := rfl

end AhlbergHoffman.A2
