/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Primary.Side

/-! # Numeric choices for the negative-link mean estimate

The structural radius is chosen before
the request, geometry and scale. Divisibility and scale size are chosen
from the plan, before the input road. No moment estimate is a field.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Classical NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

open AhlbergHoffman.Strict.R415.Integrator

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- A structural budget, chosen before the slope or the input rule. -/
def negativeMeanConstant (H : ℕ) : ℝ :=
  1000 * (2 * (16 * ((8 * H + 20 : ℕ) : ℝ) + 6) * 200 + 1)

theorem negativeMeanConstant_pos (H : ℕ) : 0 < negativeMeanConstant H := by
  unfold negativeMeanConstant
  positivity

structure MeanSide (I : Run P p S) (H : ℕ) : Prop where
  radius : 66 ≤ H
  plan_radius : I.plan.H = H
  phase : Primary.phaseDivisor I.plan ∣ (I.n : ℕ)
  scale : 100 * (1 + ‖I.plan.g.frame.toContinuousLinearMap‖) ≤ (I.n : ℝ)

theorem mean_phaseDivisor_pos {f : FlatFace μ} (b : Plan f) :
    0 < Primary.phaseDivisor b := by
  unfold Primary.phaseDivisor Primary.wallDenominator
  positivity

def meanThreshold {f : FlatFace μ} (b : Plan f) : ℕ+ × ℕ+ :=
  (⟨Primary.phaseDivisor b, mean_phaseDivisor_pos b⟩,
    ⟨⌈100 * (1 + ‖b.g.frame.toContinuousLinearMap‖)⌉₊ + 1, by omega⟩)

theorem meanThreshold_spec {f : FlatFace μ} (b : Plan f) (n : ℕ+)
    (hdiv : ((meanThreshold b).1 : ℕ) ∣ (n : ℕ)) (hn : (meanThreshold b).2 ≤ n) :
    Primary.phaseDivisor b ∣ (n : ℕ) ∧
      100 * (1 + ‖b.g.frame.toContinuousLinearMap‖) ≤ (n : ℝ) := by
  refine ⟨hdiv, ?_⟩
  have hceil := Nat.le_ceil (100 * (1 + ‖b.g.frame.toContinuousLinearMap‖))
  have hnat : ⌈100 * (1 + ‖b.g.frame.toContinuousLinearMap‖)⌉₊ ≤ (n : ℕ) := by
    change ⌈100 * (1 + ‖b.g.frame.toContinuousLinearMap‖)⌉₊ + 1 ≤ (n : ℕ) at hn
    omega
  exact hceil.trans (by exact_mod_cast hnat)

end AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates
