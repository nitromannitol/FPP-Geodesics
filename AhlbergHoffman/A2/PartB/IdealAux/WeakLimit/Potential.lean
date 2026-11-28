/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Events
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Shape.Radial
public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.Space

/-!
# Finite-target cocycles

Differences of passage times to any fixed target are exact cocycles, are dominated by passage time,
and are measurable when the target is a measurable coordinate of a retained path family.
-/

@[expose] public section

open MeasureTheory
open AhlbergHoffman
open scoped NNReal

namespace AhlbergHoffman.A2.PartB.Ideal

/-- The passage-time potential to the `N`-th point of the root-zero retained path. -/
noncomputable def finiteTargetPotential (G : Config → WeakVertex → ℕ → WeakVertex)
    (ω : Config) (N : ℕ) (x : WeakVertex) : ℝ :=
  (passageTime ω x (G ω 0 N) : ℝ)

/-- The difference of finite-target potentials. -/
noncomputable def finiteTargetCocycle (G : Config → WeakVertex → ℕ → WeakVertex)
    (ω : Config) (N : ℕ) (x y : WeakVertex) : ℝ :=
  finiteTargetPotential G ω N x - finiteTargetPotential G ω N y

theorem finiteTargetCocycle_isCocycle (G : Config → WeakVertex → ℕ → WeakVertex)
    (ω : Config) (N : ℕ) : IsCocycle (finiteTargetCocycle G ω N) := by
  intro x y z
  dsimp [finiteTargetCocycle]
  ring

theorem finiteTargetCocycle_isDominated (G : Config → WeakVertex → ℕ → WeakVertex)
    (ω : Config) (N : ℕ) : IsDominated ω (finiteTargetCocycle G ω N) := by
  intro x y
  let t := G ω 0 N
  have h₁ := Shape.passageTime_triangle ω x y t
  have h₂ := Shape.passageTime_triangle ω y x t
  rw [Shape.passageTime_symm ω y x] at h₂
  have h₁r : (passageTime ω x t : ℝ) ≤
      (passageTime ω x y : ℝ) + (passageTime ω y t : ℝ) := by exact_mod_cast h₁
  have h₂r : (passageTime ω y t : ℝ) ≤
      (passageTime ω x y : ℝ) + (passageTime ω x t : ℝ) := by exact_mod_cast h₂
  change |(passageTime ω x t : ℝ) - (passageTime ω y t : ℝ)| ≤
    (passageTime ω x y : ℝ)
  rw [abs_le]
  constructor
  · linarith
  · linarith

theorem measurable_familyCoordinate {G : Config → WeakVertex → ℕ → WeakVertex}
    (hG : Measurable G) (x : WeakVertex) (n : ℕ) : Measurable (fun ω => G ω x n) :=
  (measurable_pi_apply n).comp ((measurable_pi_apply x).comp hG)

theorem measurable_finiteTargetPotential {G : Config → WeakVertex → ℕ → WeakVertex}
    (hG : Measurable G) (N : ℕ) (x : WeakVertex) :
    Measurable (fun ω => finiteTargetPotential G ω N x) := by
  change Measurable (fun ω => (passageTime ω x (G ω 0 N) : ℝ))
  exact (Transfer.measurable_passageTime_selected measurable_id measurable_const
    (measurable_familyCoordinate hG 0 N)).coe_nnreal_real

theorem measurable_finiteTargetCocycle {G : Config → WeakVertex → ℕ → WeakVertex}
    (hG : Measurable G) (N : ℕ) (x y : WeakVertex) :
    Measurable (fun ω => finiteTargetCocycle G ω N x y) := by
  exact (measurable_finiteTargetPotential hG N x).sub
    (measurable_finiteTargetPotential hG N y)

end AhlbergHoffman.A2.PartB.Ideal
