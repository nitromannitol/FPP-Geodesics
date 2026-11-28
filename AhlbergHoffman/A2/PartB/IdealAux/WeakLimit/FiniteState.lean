/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.FiniteArrow
public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.MarkedState

/-!
# The measurable finite-target marked state

The base state keeps the original environment and full path family, and adds the arrows selected
toward a finite point of the retained root path together with the associated finite-target
cocycle.
-/

@[expose] public section

open MeasureTheory
open AhlbergHoffman
open AhlbergHoffman.Planar
open scoped NNReal

namespace AhlbergHoffman.A2.PartB.Ideal

/-- The marked state using the `N`-th point of `G(0)` as its finite target. -/
noncomputable def finiteTargetState (G : Config → WeakVertex → ℕ → WeakVertex)
    (N : ℕ) (ω : Config) : WeakState :=
  weakStateMk ω (G ω)
    (fun x => finiteTargetDisplacement ω x (G ω 0 N))
    (finiteTargetCocycle G ω N)

@[simp] theorem finiteTargetState_env (G : Config → WeakVertex → ℕ → WeakVertex)
    (N : ℕ) (ω : Config) : weakStateEnv (finiteTargetState G N ω) = ω := by
  simp [finiteTargetState]

@[simp] theorem finiteTargetState_family (G : Config → WeakVertex → ℕ → WeakVertex)
    (N : ℕ) (ω : Config) : weakStateFamily (finiteTargetState G N ω) = G ω := by
  funext x n
  simp [finiteTargetState]

@[simp] theorem finiteTargetState_arrow (G : Config → WeakVertex → ℕ → WeakVertex)
    (N : ℕ) (ω : Config) (x : WeakVertex) :
    weakStateArrow (finiteTargetState G N ω) x =
      finiteTargetDisplacement ω x (G ω 0 N) := by
  rfl

@[simp] theorem finiteTargetState_cocycle (G : Config → WeakVertex → ℕ → WeakVertex)
    (N : ℕ) (ω : Config) (x y : WeakVertex) :
    weakStateCocycle (finiteTargetState G N ω) x y = finiteTargetCocycle G ω N x y := by
  rfl

theorem finiteTargetCocycle_eq_weight_of_tight {G : Config → WeakVertex → ℕ → WeakVertex}
    {ω : Config} {N : ℕ} {x : WeakVertex} {k : Fin 4}
    (h : finiteTargetTight ω x (G ω 0 N) k) :
    finiteTargetCocycle G ω N x (x + Planar.unitVec k) =
      (ω (R418.Exist.nbrEdge x k) : ℝ) := by
  change (passageTime ω x (G ω 0 N) : ℝ) -
      (passageTime ω (x + Planar.unitVec k) (G ω 0 N) : ℝ) = _
  change passageTime ω x (G ω 0 N) =
    ω (R418.Exist.nbrEdge x k) + passageTime ω (x + Planar.unitVec k) (G ω 0 N) at h
  have hreal := congrArg (fun t : ℝ≥0 => (t : ℝ)) h
  simp only [NNReal.coe_add] at hreal
  rw [hreal]
  ring

theorem measurable_finiteTargetState {G : Config → WeakVertex → ℕ → WeakVertex}
    (hG : Measurable G) (N : ℕ) : Measurable (finiteTargetState G N) := by
  apply measurable_weakStateMk measurable_id hG
  · intro x
    exact measurable_finiteTargetDisplacement (measurable_familyCoordinate hG 0 N) x
  · intro x y
    exact measurable_finiteTargetCocycle hG N x y

end AhlbergHoffman.A2.PartB.Ideal
