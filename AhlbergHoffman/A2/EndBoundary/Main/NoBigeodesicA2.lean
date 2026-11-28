/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem
public import AhlbergHoffman.Bigeo.Part2.BigeoEventAux
public import AhlbergHoffman.Bigeo.Part1.Obligations.Prelim
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.LineSelection
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.AtMostTwo
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.OppositeDirections
public import AhlbergHoffman.A2.EndBoundary.Obligations.Row.NoOccupiedSite

/-!
# Absence of bigeodesics under Assumption A2

The statement is that of `AhlbergHoffman.A2.no_bigeodesic_a2` (Part IV, Theorem 1.1). The proof assembles the
selection of lines, the count of ends in a group, the opposite directions of the two ends of a line and the row
argument (Part IV, Sections 2 to 6).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology


namespace AhlbergHoffman.A2.EndBoundary.Main

/-- **Absence of bigeodesics under A2** (Part IV, Theorem 1.1). Under Assumption A2, the event
that a bigeodesic exists anywhere in `ℤ²` belongs to the Borel σ-algebra and has probability `0`. -/
theorem no_bigeodesic_a2 (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    MeasurableSet {ω : Config | ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g} ∧
      P {ω : Config | ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g} = 0 :=
  by
  refine ⟨?_, ?_⟩
  · change MeasurableSet Bigeo.bigeodesicEvent
    rw [Bigeo.Part2.bigeodesicEvent_eq_iUnion]
    exact MeasurableSet.iUnion fun z =>
      Bigeo.Part1.measurableSet_nonempty_of_isFClosed (Bigeo.Part2.isFClosed_codeSet z)
  obtain ⟨μ, hμ, -, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  obtain ⟨q, hqm, hqc, hql⟩ := EndBoundary.exists_lineSelection P hP
  have hthree := EndBoundary.ae_not_three_in_group P hP μ hμ q hqm hqc hql
  have hopp := EndBoundary.ae_opposite_singleton_directions P hP μ hμ q hqm hqc hql hthree
  have h0 : ∀ o : ℤ × ℤ, P {ω | IsOccupied ω o} = 0 := fun o =>
    EndBoundary.measure_isOccupied_eq_zero P hP μ hμ q hqm hqc hql hthree hopp o
  refine measure_mono_null ?_ (measure_iUnion_null h0)
  rintro ω ⟨g, hg, hb⟩
  exact Set.mem_iUnion.2 ⟨g 0, g, hg, hb, 0, rfl⟩

end AhlbergHoffman.A2.EndBoundary.Main
