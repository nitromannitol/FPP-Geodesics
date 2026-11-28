/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.WindowSupports

/-! # Ordered numerical choices for local comparison

The choices
64 and 100 are structural, before s. The progression and threshold
depend only on the plan, before n and the input roads, and even before C,c₀.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison

open AhlbergHoffman.Strict.R415.Integrator Deterministic.Slots

structure PlanSide {μ : PlaneNorm} {f : FlatFace μ} (b : Plan f) : Prop where
  radius : 64 ≤ b.H
  coefficient : 100 ≤ b.Cnet

def scaleThreshold {μ : PlaneNorm} {f : FlatFace μ} (b : Plan f) : ℕ+ :=
  ⟨⌈‖(networkFrame b.g).toContinuousLinearMap‖⌉₊+1, by omega⟩

structure Side {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ}
    {μ : PlaneNorm} {S : Schedule μ} (I : Run P p S) : Prop where
  plan : PlanSide I.plan
  divisible : PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)
  large : scaleThreshold I.plan ≤ I.n

theorem scale_of_large {μ : PlaneNorm} {f : FlatFace μ} (b : Plan f) (n : ℕ+)
    (hn : scaleThreshold b ≤ n) : ‖(networkFrame b.g).toContinuousLinearMap‖ ≤ (n : ℝ) := by
  have hceil := Nat.le_ceil ‖(networkFrame b.g).toContinuousLinearMap‖
  have hn' : ⌈‖(networkFrame b.g).toContinuousLinearMap‖⌉₊+1 ≤ (n : ℕ) := hn
  have hc : (⌈‖(networkFrame b.g).toContinuousLinearMap‖⌉₊ : ℝ) ≤ n := by exact_mod_cast (show
    ⌈‖(networkFrame b.g).toContinuousLinearMap‖⌉₊ ≤ (n : ℕ) by omega)
  exact hceil.trans hc

theorem Side.scale {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ}
    {μ : PlaneNorm} {S : Schedule μ} {I : Run P p S} (h : Side I) :
    ‖(networkFrame I.plan.g).toContinuousLinearMap‖ ≤ (I.n : ℝ) :=
  scale_of_large I.plan I.n h.large

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison
