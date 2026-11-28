/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.Space

/-!
# Continuous coordinate maps on the marked state space

The environmental factor, retained path from a fixed root, arrow at a fixed vertex, and cocycle
value at a fixed pair are continuous coordinate maps. These maps are used to pass marginals and
closed prefix events to a weak limit.
-/

@[expose] public section

open Topology TopologicalSpace

namespace AhlbergHoffman.A2.PartB.Ideal

/-- The environment projection is continuous. -/
theorem continuous_weakStateEnv : Continuous weakStateEnv := by
  apply continuous_pi
  intro e
  exact continuous_fst.comp (continuous_apply (weakWeightIndex e))

/-- A retained path from a fixed root is a continuous function of the state. -/
theorem continuous_weakStatePath (x : WeakVertex) :
    Continuous (fun w : WeakState => weakStateFamily w x) := by
  apply continuous_pi
  intro n
  exact (continuous_fst.comp continuous_snd).comp (continuous_apply (weakFamilyIndex x n))

/-- An arrow at a fixed vertex is a continuous function of the state. -/
theorem continuous_weakStateArrowAt (x : WeakVertex) :
    Continuous (fun w : WeakState => weakStateArrow w x) := by
  exact (continuous_fst.comp continuous_snd).comp (continuous_apply (weakArrowIndex x))

/-- A cocycle value at a fixed pair is a continuous function of the state. -/
theorem continuous_weakStateCocycleAt (x y : WeakVertex) :
    Continuous (fun w : WeakState => weakStateCocycle w x y) := by
  exact (continuous_snd.comp continuous_snd).comp (continuous_apply (weakCocycleIndex x y))

theorem measurable_weakStateEnv : Measurable weakStateEnv := continuous_weakStateEnv.measurable

theorem measurable_weakStatePath (x : WeakVertex) :
    Measurable (fun w : WeakState => weakStateFamily w x) :=
  (continuous_weakStatePath x).measurable

theorem measurable_weakStateArrowAt (x : WeakVertex) :
    Measurable (fun w : WeakState => weakStateArrow w x) :=
  (continuous_weakStateArrowAt x).measurable

theorem measurable_weakStateCocycleAt (x y : WeakVertex) :
    Measurable (fun w : WeakState => weakStateCocycle w x y) :=
  (continuous_weakStateCocycleAt x y).measurable

end AhlbergHoffman.A2.PartB.Ideal
