/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Access.TunnelClass
public import AhlbergHoffman.Strict.R415.Recipes.Access.Sparse
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.Measurability
import Mathlib.Tactic

/-! # The access network and the local test types on the world

The network consists of two unit-spaced road families in `(A,B)` coordinates; an `A`-road
has nominal equation `ξ₂ = j`, a `B`-road `ξ₁ = i`. Also defined here are the cut cells,
road labels, reference centers, windows, the test types with a reference index `z` and a
closed polygon `D₀ = z + D_t`, and the internal improvement of a test.

All roads are the integrator's realizations `Gauges.road` in the access world,
whose environment is the original one (`WorldKind.access` retains every edge).
The canonical `B`-walls are `Gauges.wallCopy`; the auxiliary `A`-roads use the
comparison road kind with the deterministic phase zero. Gauges at occurrences are the
integrator's marked gauges interpolated along the road.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Access

open _root_.AhlbergHoffman.Strict.R415.Integrator

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm} {S : Schedule μ}

/-- A road of the access network: family `0` is the `A`-road `ξ₂ = index`, family `1`
the canonical `B`-wall `ξ₁ = index`. -/
structure RoadLabel where
  family : Fin 2
  index : ℤ

/-- A local access test type, relative to its reference index:
the incoming and outgoing road labels and cut cells, the window half-width, the box
radius and the two relative `h`-slab levels of its closed polygon. -/
structure TestType where
  incoming : RoadLabel
  outgoing : RoadLabel
  inCell : ℤ × ℤ
  outCell : ℤ × ℤ
  window : ℕ
  box : ℕ
  slabLow : ℚ
  slabHigh : ℚ

/-- Integer coordinates of a site. -/
def siteVec (z : Site) : ℤ × ℤ := (siteCoord z 0, siteCoord z 1)

/-- Translate a road label by a site: `A`-road levels move with `ξ₂`, `B`-wall levels
with `ξ₁`. -/
def shiftLabel (ℓ : RoadLabel) (z : Site) : RoadLabel :=
  ⟨ℓ.family, ℓ.index + if ℓ.family = 0 then (siteVec z).2 else (siteVec z).1⟩

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

end Gauged

end AhlbergHoffman.Strict.R415.Recipes.Access
