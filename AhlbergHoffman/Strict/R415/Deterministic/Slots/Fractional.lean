/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Deterministic.Slots.Costs
public import AhlbergHoffman.Strict.MI.MetricGraph.Walks
public import AhlbergHoffman.Strict.Roads.Positions

/-! # Fractional spare cuts, seam accounting and transition costs

A marked spare cut may lie in the interior of
an edge. The physical transition follows the original occurrence order and keeps
the fractional edge cost, including when that edge has weight zero; no physical
reverse travel implements a signed bookkeeping identity. A concatenation of
physical pieces whose world gauges change at the seams has corrected cost equal to
the sum of the pieces' own corrected costs plus every seam difference
(every gauge change is included in `C_j^±`).

None of these statements involves a measure.
-/

@[expose] public noncomputable section

open scoped NNReal

namespace AhlbergHoffman.Strict.R415.Deterministic.Slots

/-! ### Forward walks to and from a fractional occurrence -/

def copyGraphWalk {x y x' y' : MetricGraphPoint} (p : MetricGraphWalk x y)
    (hx : x = x') (hy : y = y') : MetricGraphWalk x' y' := by
  cases hx
  cases hy
  exact p

theorem cost_copyGraphWalk (ω : Config) {x y x' y' : MetricGraphPoint}
    (p : MetricGraphWalk x y) (hx : x = x') (hy : y = y') :
    metricGraphWalkCost ω (copyGraphWalk p hx hy) = metricGraphWalkCost ω p := by
  cases hx
  cases hy
  rfl

def occurrenceHeadStep (R : ParametrizedWalk) (u : ℝ) :
    MetricGraphStep (MetricGraph.vertex (R.1.1 ⌊u⌋)) (Roads.walkPointGraph R u) :=
  ⟨R.1.1 ⌊u⌋, R.1.1 (⌊u⌋ + 1), R.2.1 _, 0,
    ⟨u - (⌊u⌋ : ℤ), Roads.occurrenceFraction_nonneg u, Roads.occurrenceFraction_le_one u⟩,
    by simp [MetricGraph.vertex], by rfl⟩

def occurrenceTailStep (R : ParametrizedWalk) (u : ℝ) :
    MetricGraphStep (Roads.walkPointGraph R u) (MetricGraph.vertex (R.1.1 (⌊u⌋ + 1))) :=
  ⟨R.1.1 ⌊u⌋, R.1.1 (⌊u⌋ + 1), R.2.1 _,
    ⟨u - (⌊u⌋ : ℤ), Roads.occurrenceFraction_nonneg u, Roads.occurrenceFraction_le_one u⟩, 1,
    by rfl, by simp [MetricGraph.vertex]⟩

/-- Forward road travel from the vertex occurrence `i` to the occurrence coordinate `u`. -/
def vertexToOccurrence (R : ParametrizedWalk) (i : ℤ) (u : ℝ) (hi : (i : ℝ) ≤ u) :
    MetricGraphWalk (Roads.walkPointGraph R i) (Roads.walkPointGraph R u) :=
  copyGraphWalk
    (MetricGraph.append (MetricGraph.liftWalk (forwardPortion R i ⌊u⌋ (Int.le_floor.mpr hi)))
      (.cons (occurrenceHeadStep R u) (.nil _)))
    (Roads.walkPointGraph_int R i).symm rfl

/-- Forward road travel from the occurrence coordinate `u` to the vertex occurrence `j`. -/
def occurrenceToVertex (R : ParametrizedWalk) (u : ℝ) (j : ℤ) (hj : u ≤ (j : ℝ)) :
    MetricGraphWalk (Roads.walkPointGraph R u) (Roads.walkPointGraph R j) :=
  if he : u = (j : ℝ) then copyGraphWalk (.nil _) (congrArg (Roads.walkPointGraph R) he).symm rfl
  else copyGraphWalk
    (.cons (occurrenceTailStep R u)
      (MetricGraph.liftWalk (forwardPortion R (⌊u⌋ + 1) j
        (by have hh := Int.floor_lt.mpr (lt_of_le_of_ne hj he); omega))))
    rfl (Roads.walkPointGraph_int R j).symm

theorem cost_occurrenceHeadStep (ω : Config) (R : ParametrizedWalk) (u : ℝ) :
    (metricGraphStepCost ω (occurrenceHeadStep R u) : ℝ) =
      (u - (⌊u⌋ : ℤ)) * (ω ⟨s(R.1.1 ⌊u⌋, R.1.1 (⌊u⌋ + 1)), R.2.1 _⟩ : ℝ) := by
  simp [metricGraphStepCost, occurrenceHeadStep]

theorem cost_occurrenceTailStep (ω : Config) (R : ParametrizedWalk) (u : ℝ) :
    (metricGraphStepCost ω (occurrenceTailStep R u) : ℝ) =
      (1 - (u - (⌊u⌋ : ℤ))) * (ω ⟨s(R.1.1 ⌊u⌋, R.1.1 (⌊u⌋ + 1)), R.2.1 _⟩ : ℝ) := by
  simp [metricGraphStepCost, occurrenceTailStep]

/-- The cost of the forward fractional walk is the literal fractional occurrence cost. -/
theorem cost_vertexToOccurrence (ω : Config) (R : ParametrizedWalk) (i : ℤ) (u : ℝ)
    (hi : (i : ℝ) ≤ u) :
    (metricGraphWalkCost ω (vertexToOccurrence R i u hi) : ℝ) =
      Roads.fractionalOccurrenceCost ω R i u := by
  rw [vertexToOccurrence, cost_copyGraphWalk, MetricGraph.walkCost_append,
    MetricGraph.walkCost_liftWalk]
  simp only [metricGraphWalkCost, add_zero, NNReal.coe_add]
  rw [cost_forwardPortion, cost_occurrenceHeadStep,
    Roads.fractionalOccurrenceCost_eq_primitive ω R hi, Roads.interpolateSequence_int]
  simp only [Roads.interpolateSequence, Roads.costPrimitive, Roads.integerPrimitive_add_one]
  ring

theorem cost_occurrenceToVertex (ω : Config) (R : ParametrizedWalk) (u : ℝ) (j : ℤ)
    (hj : u ≤ (j : ℝ)) :
    (metricGraphWalkCost ω (occurrenceToVertex R u j hj) : ℝ) =
      Roads.fractionalOccurrenceCost ω R u j := by
  unfold occurrenceToVertex
  split_ifs with he
  · rw [cost_copyGraphWalk, metricGraphWalkCost,
      Roads.fractionalOccurrenceCost_eq_primitive ω R hj, he, sub_self]
    rfl
  · rw [cost_copyGraphWalk, metricGraphWalkCost, MetricGraph.walkCost_liftWalk, NNReal.coe_add,
      cost_occurrenceTailStep, cost_forwardPortion,
      Roads.fractionalOccurrenceCost_eq_primitive ω R hj, Roads.interpolateSequence_int]
    simp only [Roads.interpolateSequence, Roads.costPrimitive, Roads.integerPrimitive_add_one]
    ring

/-! ### Corrected metric-graph costs and seams -/

/-! ### Lattice routes as metric-graph walks -/

/-! ### Transitions ending or starting at a fractional spare cut -/

end AhlbergHoffman.Strict.R415.Deterministic.Slots
