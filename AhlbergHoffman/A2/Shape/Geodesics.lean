/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Shape.Basic
public import AhlbergHoffman.A2.Shape.GeodesicsAux

/-!
# Finite balls and unique geodesics

Since `μ` is a norm, `{z : T(x, z) ≤ C}` is finite for every `C < ∞`; loop erasure in
positive weights reduces minimization between `x` and `y` to finitely many simple paths, and A2 (iv)
makes the minimizer `G(x, y)` unique.

* Finite balls (deterministic): the fixed-root shape estimate at the origin and a norm `μ` give finite balls
  at every root (`T(x, y) ≥ T(0, y) - T(0, x)`);
* existence of geodesics (deterministic): with finite balls at `u`, every `v` is joined to `u` by a geodesic simple
  path (a walk of cost at most that of a fixed walk stays in a finite ball; loop erasure does not
  increase the cost);
* no ties: under A2 (iv), almost surely distinct simple paths with the same endpoints have different
  costs (their edge sets differ, `R418.edgeList_toFinset_ne`; countably many pairs).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

/-- **Finite balls.** -/
theorem finite_passageTime_le_of_tendsto (μ : PlaneNorm) (ω : Config)
    (h : Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| / ‖toPlane z‖)
      cofinite (𝓝 0))
    (x : ℤ × ℤ) (r : ℝ) : {y : ℤ × ℤ | (passageTime ω x y : ℝ) ≤ r}.Finite :=
  finite_passageTime_le_of_tendsto' μ ω h x r

/-- **Existence of geodesics**: finite balls at `u` give a geodesic simple path
from `u` to every `v`. -/
theorem exists_isPath_isGeodesic_of_finite (ω : Config) (u : ℤ × ℤ)
    (h : ∀ r : ℝ, {y : ℤ × ℤ | (passageTime ω u y : ℝ) ≤ r}.Finite) (v : ℤ × ℤ) :
    ∃ p : grid.Walk u v, p.IsPath ∧ IsGeodesic ω p :=
  exists_isPath_isGeodesic_of_finite' ω u h v

/-- **No ties between simple paths** (A2 (iv)). -/
theorem ae_walkCost_ne_of_hasNoTies {P : Measure Config} (hties : HasNoTies P) :
    ∀ᵐ ω ∂P, ∀ (u v : ℤ × ℤ) (p q : grid.Walk u v), p.IsPath → q.IsPath → p ≠ q →
      walkCost ω p ≠ walkCost ω q :=
  ae_walkCost_ne_of_hasNoTies' hties

end AhlbergHoffman.A2
