/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.WorldLocal
import Mathlib.Tactic

/-! # The localized link infimum is a function of its data

`Links.Crossing I w j row ω` depends on the sample only through the two walls and their centers.
`CrossingOf` is the same class with these data as parameters, `crossingEquiv` the field-by-field
identification, and `localInfimum_eq_infOf` writes the localized infimum as a
function of the walls, centers, masked environment and marked gauges; equal data give equal links
(`localInfimum_congr`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Output AhlbergHoffman.Strict.R415.Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- The crossing class of `Links.Crossing` with its walls `W₀, W₁` and centers `c₀, c₁` as
parameters. -/
structure CrossingOf (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (W₀ W₁ : ParametrizedWalk)
    (c₀ c₁ : ℝ) where
  leftOccurrence : ℝ
  rightOccurrence : ℝ
  left_window : |W₀.1.2 leftOccurrence - W₀.1.2 c₀| ≤ (I.plan.g.s : ℝ) / 25
  right_window : |W₁.1.2 rightOccurrence - W₁.1.2 c₁| ≤ (I.plan.g.s : ℝ) / 25
  path : MetricGraphWalk (Roads.walkPointGraph W₀ leftOccurrence)
    (Roads.walkPointGraph W₁ rightOccurrence)
  endpoint_band : ∀ x ∈ ({walkPoint W₀ leftOccurrence, walkPoint W₁ rightOccurrence} : Set Plane),
    |(Links.coordinates I w x).2 - row| ≤ (I.plan.g.s : ℝ) / 50
  endpoint_strip : ∀ x ∈ ({walkPoint W₀ leftOccurrence, walkPoint W₁ rightOccurrence} : Set Plane),
    (Links.columnCoordinate I w j) * (1 - (I.plan.g.s : ℝ)^2) - (I.plan.g.s : ℝ) / 20 ≤
      (Links.coordinates I w x).1 ∧
    (Links.coordinates I w x).1 ≤
      ((Links.columnCoordinate I w j) + 1) * (1 - (I.plan.g.s : ℝ)^2) + (I.plan.g.s : ℝ) / 20
  endpoint_drawdown : (Links.coordinates I w (walkPoint W₀ leftOccurrence)).1 -
    (I.plan.g.s : ℝ) / 20 ≤ (Links.coordinates I w (walkPoint W₁ rightOccurrence)).1
  band : ∀ (i : Fin (Links.segments path).length) (θ : unitInterval),
    |(Links.coordinates I w (Links.segmentPoint ((Links.segments path).get i) θ)).2 - row| ≤
      (I.plan.g.s : ℝ) / 50
  strip : ∀ (i : Fin (Links.segments path).length) (θ : unitInterval),
    (Links.columnCoordinate I w j) * (1 - (I.plan.g.s : ℝ)^2) - (I.plan.g.s : ℝ) / 20 ≤
      (Links.coordinates I w (Links.segmentPoint ((Links.segments path).get i) θ)).1 ∧
    (Links.coordinates I w (Links.segmentPoint ((Links.segments path).get i) θ)).1 ≤
      ((Links.columnCoordinate I w j) + 1) * (1 - (I.plan.g.s : ℝ)^2) + (I.plan.g.s : ℝ) / 20
  drawdown : ∀ (i k : Fin (Links.segments path).length) (θ φ : unitInterval),
    (i.val < k.val ∨ (i = k ∧ θ ≤ φ)) →
    (Links.coordinates I w (Links.segmentPoint ((Links.segments path).get i) θ)).1 -
        (I.plan.g.s : ℝ) / 20 ≤
      (Links.coordinates I w (Links.segmentPoint ((Links.segments path).get k) φ)).1

/-- The field-by-field identification of the crossing class with its parametrized copy. -/
def crossingEquiv (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) :
    Links.Crossing I w j row ω ≃ CrossingOf I w j row (Links.wall I w j ω) (Links.wall I w (j + 1) ω)
      (Links.center I w j row ω) (Links.center I w (j + 1) row ω) where
  toFun c := ⟨c.leftOccurrence, c.rightOccurrence, c.left_window, c.right_window, c.path,
    c.endpoint_band, c.endpoint_strip, c.endpoint_drawdown, c.band, c.strip, c.drawdown⟩
  invFun c := ⟨c.leftOccurrence, c.rightOccurrence, c.left_window, c.right_window, c.path,
    c.endpoint_band, c.endpoint_strip, c.endpoint_drawdown, c.band, c.strip, c.drawdown⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The center-adjusted crossing cost of `localCost`, as a function of its data. -/
def costOf (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (env : Config) (g₀ g₁ : ℤ → ℝ)
    (W₀ W₁ : ParametrizedWalk) (c₀ c₁ : ℝ) (c : CrossingOf I w j row W₀ W₁ c₀ c₁) : ℝ :=
  P2.rawOccurrenceCost I.f.h env W₀ c₀ c.leftOccurrence +
    ((metricGraphWalkCost env c.path : ℝ) -
      I.f.h (walkPoint W₁ c.rightOccurrence - walkPoint W₀ c.leftOccurrence)) +
    P2.rawOccurrenceCost I.f.h env W₁ c.rightOccurrence c₁ +
    P2.interpolatedGauge I.f.h env W₀ g₀ c₀ - P2.interpolatedGauge I.f.h env W₁ g₁ c₁

/-- The infimum of `costOf` over the parametrized crossing class. -/
def infOf (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (env : Config) (g₀ g₁ : ℤ → ℝ)
    (W₀ W₁ : ParametrizedWalk) (c₀ c₁ : ℝ) : EReal :=
  ⨅ c : CrossingOf I w j row W₀ W₁ c₀ c₁, (costOf I w j row env g₀ g₁ W₀ W₁ c₀ c₁ c : EReal)

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem localInfimum_eq_infOf (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω) :
    localInfimum hPF hp hMoment hμ I w j row ω =
      infOf I w j row (maskedEnvironment I w (linkBox I w j row) ω)
        (phasedMarkedGauge hPF hp hMoment hμ I w j ω)
        (phasedMarkedGauge hPF hp hMoment hμ I w (j + 1) ω)
        (Links.wall I w j ω) (Links.wall I w (j + 1) ω)
        (Links.center I w j row ω) (Links.center I w (j + 1) row ω) := by
  unfold localInfimum infOf
  exact ((crossingEquiv I w j row ω).iInf_congr fun _ => rfl)

/-- **Equal data give equal localized links.** -/
theorem localInfimum_congr (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) {ω ω' : I.Ω}
    (h0 : Links.wall I w j ω = Links.wall I w j ω')
    (h1 : Links.wall I w (j + 1) ω = Links.wall I w (j + 1) ω')
    (hc0 : Links.center I w j row ω = Links.center I w j row ω')
    (hc1 : Links.center I w (j + 1) row ω = Links.center I w (j + 1) row ω')
    (henv : maskedEnvironment I w (linkBox I w j row) ω =
      maskedEnvironment I w (linkBox I w j row) ω')
    (hg0 : phasedMarkedGauge hPF hp hMoment hμ I w j ω =
      phasedMarkedGauge hPF hp hMoment hμ I w j ω')
    (hg1 : phasedMarkedGauge hPF hp hMoment hμ I w (j + 1) ω =
      phasedMarkedGauge hPF hp hMoment hμ I w (j + 1) ω') :
    localInfimum hPF hp hMoment hμ I w j row ω = localInfimum hPF hp hMoment hμ I w j row ω' := by
  rw [localInfimum_eq_infOf, localInfimum_eq_infOf, h0, h1, hc0, hc1, henv, hg0, hg1]

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement
