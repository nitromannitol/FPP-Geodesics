/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.JointMarginal
public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.OrbitAverageLimit

/-!
# Retaining the environment and path-family law in a weak limit

The continuous projection from a marked state to its environment and retained family has the same
law along every square average. Portmanteau continuity then preserves that joint law in any weak
limit.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace
open scoped NNReal PiCountable

namespace AhlbergHoffman.A2.PartB.Ideal

noncomputable local instance weakPathMetric : MetricSpace (ℕ → WeakVertex) :=
  PiCountable.metricSpace

noncomputable local instance weakPathBorel : BorelSpace (ℕ → WeakVertex) :=
  Pi.borelSpace

noncomputable local instance weakPathFamilyMetric :
    MetricSpace (WeakVertex → ℕ → WeakVertex) := PiCountable.metricSpace

noncomputable local instance weakPathFamilyBorel :
    BorelSpace (WeakVertex → ℕ → WeakVertex) := Pi.borelSpace

/-- The retained environment and family are a continuous projection of the marked state. -/
theorem continuous_weakStateRetainedMark :
    Continuous (weakStateRetainedMark : WeakState → Config × (WeakVertex → ℕ → WeakVertex)) := by
  have hfamily : Continuous (weakStateFamily : WeakState → WeakVertex → ℕ → WeakVertex) := by
    apply continuous_pi
    intro x
    exact continuous_weakStatePath x
  exact continuous_weakStateEnv.prodMk hfamily

/-- The probability law of the retained environment and path-family mark. -/
noncomputable def retainedMarkProbabilityLaw (P : Measure Config) [IsProbabilityMeasure P]
    (G : Config → WeakVertex → ℕ → WeakVertex) (hG : Measurable G) :
    ProbabilityMeasure (Config × (WeakVertex → ℕ → WeakVertex)) :=
  ⟨retainedMarkLaw P G,
    (Measure.isProbabilityMeasure_map_iff
      (measurable_retainedMarkOf hG).aemeasurable).2 inferInstance⟩

end AhlbergHoffman.A2.PartB.Ideal
