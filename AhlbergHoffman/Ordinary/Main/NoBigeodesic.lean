/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.BigeoEventAux
public import AhlbergHoffman.Bigeo.Part1.Obligations.Prelim
public import AhlbergHoffman.Ordinary.Obligations.BothArms.NoBigeodesic

/-!
# Provider of the absence of bigeodesics (Part I, Sections 10 and 13, Sections 10-13)
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Ordinary.Main

/-- **The bigeodesic event is Borel** (Part I, Sections 10 and 13): bi-infinite paths are coded by words over a finite
alphabet, and the bigeodesic condition is closed in the code, so König's lemma makes its projection measurable. -/
theorem measurableSet_exists_injective_isBigeodesic :
    MeasurableSet {ω : Config | ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g} := by
  change MeasurableSet Bigeo.bigeodesicEvent
  rw [Bigeo.Part2.bigeodesicEvent_eq_iUnion]
  exact MeasurableSet.iUnion fun z =>
    Bigeo.Part1.measurableSet_nonempty_of_isFClosed (Bigeo.Part2.isFClosed_codeSet z)

/-- Provider of `AhlbergHoffman.Bigeo.no_bigeodesic` (Part I, Sections 10 and 13). -/
theorem no_bigeodesic (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P) :
    MeasurableSet {ω : Config | ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g} ∧
      P {ω : Config | ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g} = 0 :=
  ⟨measurableSet_exists_injective_isBigeodesic, measure_exists_injective_isBigeodesic_eq_zero P hP⟩

end AhlbergHoffman.Ordinary.Main
