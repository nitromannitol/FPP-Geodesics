/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.Maps
public import AhlbergHoffman.R418.Basic.Extension

/-!
# Stationary extensions from invariant marked-state laws

An invariant probability law on the marked state space with the correct environment marginal is
a stationary extension (`R418.IsStationaryExtension`) under the joint shift.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2.PartB.Ideal

/-- The marked-state shift and environment projection form a stationary extension. -/
theorem weakState_stationaryExtension {P : Measure Config} {Q : Measure WeakState}
    (hshift : ∀ z : WeakVertex, Measure.map (weakStateShift z) Q = Q)
    (henv : Measure.map weakStateEnv Q = P) :
    R418.IsStationaryExtension P Q weakStateShift weakStateEnv := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z
    exact ⟨(continuous_weakStateShift z).measurable, hshift z⟩
  · exact weakStateShift_zero
  · exact weakStateShift_add
  · exact ⟨measurable_weakStateEnv, henv⟩
  · intro z w
    simp [R418.envAct, AhlbergHoffman.A2.latticeShift_eq_shift]

end AhlbergHoffman.A2.PartB.Ideal
