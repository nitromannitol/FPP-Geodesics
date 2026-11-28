/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.A2.Statements.AssumptionA2
import AhlbergHoffman.Bigeo.Part2.Obligations.Final
import AhlbergHoffman.A2.PartF.Obligations.Main

/-!
# Proof of `AhlbergHoffman.A2.no_bigeodesic_a2`

* The event is measurable: it is by definition the event `Bigeo.bigeodesicEvent`, whose
  measurability is `AhlbergHoffman.Bigeo.Part2.measurableSet_bigeodesicEvent`.
* It has probability `0`: under A2 it cannot have positive probability
  (`PartF.false_of_measure_bigeodesicEvent_pos`).
-/

public section

open MeasureTheory

namespace AhlbergHoffman.A2.Extension.Providers.NoBigeodesicA2

/-- **No bigeodesics under A2.** Under Assumption A2, the event that a bigeodesic exists anywhere
in `ℤ²` belongs to the Borel σ-algebra and has probability `0`. -/
theorem no_bigeodesic_a2 (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    MeasurableSet {ω : Config | ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g} ∧
      P {ω : Config | ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g} = 0 :=
  by
  -- the event is Borel (`Bigeo.bigeodesicEvent` is this event)
  refine ⟨Bigeo.Part2.measurableSet_bigeodesicEvent, ?_⟩
  -- positive probability is impossible under A2
  by_contra h
  exact PartF.false_of_measure_bigeodesicEvent_pos P hP (pos_iff_ne_zero.mpr h)

end AhlbergHoffman.A2.Extension.Providers.NoBigeodesicA2
