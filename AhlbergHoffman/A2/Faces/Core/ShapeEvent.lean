/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Shape.Roots
public import AhlbergHoffman.Statements.IsShapeNorm

/-!
# The metric shape event `Ω_metric`

The shape lemma (Part II, Lemma 2.1 and (2.1), `lem:shape`) works on one invariant full event `Ω_metric` on which the weights are positive,
the passage metric is proper, finite geodesics are unique, and `T(x, x + z) = μ(z) + o(|z|)` at every
fixed lattice root `x`. The local oscillation bound `eq:osc` of the same lemma is not part of this
event: it is not used downstream, and its Lean form ("for some `p > 2`") is
`A2.exists_ae_energy_bound`.

* `IsShapeConfig μ ω`: `ω ∈ Ω_metric` for the norm `μ`.
-/

open Filter MeasureTheory
open scoped Topology

@[expose] public section

namespace AhlbergHoffman.A2

/-- `ω` lies in the metric shape event `Ω_metric` of `lem:shape` for the norm `μ`
(Part II, Lemma 2.1): positive weights, finite metric balls, unique finite geodesics
(`IsMetricConfig`), and the rooted shape estimate `T(x, x + z) = μ(z) + o(|z|)` at every lattice root. -/
def IsShapeConfig (μ : PlaneNorm) (ω : Config) : Prop :=
  IsMetricConfig ω ∧ ∀ x : ℤ × ℤ, Tendsto (fun z : ℤ × ℤ =>
    |(passageTime ω x (x + z) : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0)

/-- The metric part of the shape event. -/
theorem IsShapeConfig.isMetricConfig {μ : PlaneNorm} {ω : Config} (h : IsShapeConfig μ ω) :
    IsMetricConfig ω :=
  h.1

/-- The rooted shape estimate at every lattice root `x`. -/
theorem IsShapeConfig.tendsto {μ : PlaneNorm} {ω : Config} (h : IsShapeConfig μ ω) (x : ℤ × ℤ) :
    Tendsto (fun z : ℤ × ℤ =>
      |(passageTime ω x (x + z) : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0) :=
  h.2 x

/-- Unfolding of `IsShapeConfig`. -/
theorem isShapeConfig_iff {μ : PlaneNorm} {ω : Config} :
    IsShapeConfig μ ω ↔ IsMetricConfig ω ∧ ∀ x : ℤ × ℤ, Tendsto (fun z : ℤ × ℤ =>
      |(passageTime ω x (x + z) : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖) cofinite (𝓝 0) :=
  Iff.rfl

/-- **The metric shape event has full probability** under A2, for any shape norm `μ`. -/
theorem ae_isShapeConfig (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) : ∀ᵐ ω ∂P, IsShapeConfig μ ω := by
  filter_upwards [ae_isMetricConfig P hP,
    ae_forall_root_tendsto_of_isShapeNorm hP.ergodic.1 hμ] with ω h1 h2
  exact ⟨h1, h2⟩

end AhlbergHoffman.A2
