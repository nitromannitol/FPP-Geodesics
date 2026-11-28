/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem
public import AhlbergHoffman.A2.Statements.Main.UniqueGeodesics
public import AhlbergHoffman.A2.Shape.Geodesics
public import AhlbergHoffman.Infra.RayGlue

/-!
# The metric event and finite geodesics as vertex sets

There is one translation-invariant full-probability event `Ω_metric` on which every edge
weight is strictly positive, metric balls are finite, and finite geodesics `Geo(x, y)` exist uniquely
between all `x, y ∈ ℤ²`.

* `IsMetricConfig ω`: the three defining properties of `Ω_metric` at the configuration `ω`
  (positivity of every weight, finite metric balls at every root, a unique geodesic walk between any two
  points). Translation invariance of the event is a property (`ω ∈ Ω_metric ↔ θ_z ω ∈ Ω_metric`), not part
  of the definition.
* `IsGeodesicPrefixLimit ω x y k`: the infinite path `k` is a subsequential limit, in finite prefixes, of
  the finite geodesics from `x` to the points `y j` (every subsequential prefix limit
  of `Geo(x, h_j)`): for every depth `m`, infinitely many `j` have a geodesic walk from `x` to `y j` longer
  than `m` whose first `m + 1` vertices are those of `k`. (By a diagonal argument this is the same as
  convergence of all prefixes along one subsequence.)
* `geoSet ω u v`: the vertices of `Geo(u, v)`, written as the set of vertices visited by some geodesic walk
  from `u` to `v`. On the metric event the geodesic walk is unique and
  simple, so this is the vertex set of `Geo(u, v)` (`geoSet_eq_support`). `Geo(u, v)` is only defined
  where a unique simple minimizing path exists; every statement that mentions `geoSet` uses it on
  the metric event or almost surely under A2, where the two agree.

Proved here: `ae_isMetricConfig` (the event has full probability under A2), `geoSet_eq_support`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal Topology

namespace AhlbergHoffman.A2

/-- The configuration `ω` lies in the metric event `Ω_metric`: every edge
weight is positive, every metric ball `{y : T(x, y) ≤ r}` is finite, and any two points are joined by
exactly one geodesic walk. -/
def IsMetricConfig (ω : Config) : Prop :=
  (∀ e : Edge, 0 < ω e) ∧ (∀ (x : ℤ × ℤ) (r : ℝ), {y : ℤ × ℤ | (passageTime ω x y : ℝ) ≤ r}.Finite) ∧
    ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p

/-- The vertex set of the finite geodesic `Geo(u, v)`: the vertices visited by a geodesic
walk from `u` to `v`. -/
def geoSet (ω : Config) (u v : ℤ × ℤ) : Set (ℤ × ℤ) :=
  {z | ∃ p : grid.Walk u v, IsGeodesic ω p ∧ z ∈ p.support}

/-- `k` is a subsequential prefix limit of the finite geodesics from `x` to `y j`. -/
def IsGeodesicPrefixLimit (ω : Config) (x : ℤ × ℤ) (y : ℕ → ℤ × ℤ) (k : ℕ → ℤ × ℤ) : Prop :=
  ∀ m : ℕ, ∃ᶠ j in atTop, ∃ p : grid.Walk x (y j), IsGeodesic ω p ∧ m < p.length ∧
    ∀ i ≤ m, p.getVert i = k i

theorem mem_geoSet {ω : Config} {u v z : ℤ × ℤ} :
    z ∈ geoSet ω u v ↔ ∃ p : grid.Walk u v, IsGeodesic ω p ∧ z ∈ p.support :=
  Iff.rfl

/-- On the metric event `geoSet ω u v` is the vertex set of `Geo(u, v)`: the unique geodesic walk
from `u` to `v` is a simple path, and its vertices are exactly the points of `geoSet ω u v`. -/
theorem geoSet_eq_support {ω : Config} (hω : IsMetricConfig ω) (u v : ℤ × ℤ) :
    ∃ p : grid.Walk u v, p.IsPath ∧ IsGeodesic ω p ∧ (∀ q : grid.Walk u v, IsGeodesic ω q → q = p) ∧
      geoSet ω u v = {z | z ∈ p.support} := by
  obtain ⟨p, hp, huniq⟩ := hω.2.2 u v
  refine ⟨p, Glue.isPath_of_isGeodesic hω.1 hp, hp, huniq, Set.ext fun z => ⟨?_, fun hz => ⟨p, hp, hz⟩⟩⟩
  rintro ⟨q, hq, hz⟩
  rwa [huniq q hq] at hz

/-- **The metric event has full probability** under A2. -/
theorem ae_isMetricConfig (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    ∀ᵐ ω ∂P, IsMetricConfig ω := by
  obtain ⟨μ, hμ, -⟩ := exists_isShapeNorm_of_assumptionA2 P hP
  filter_upwards [ae_pos_and_existsUnique_geodesic_of_assumptionA2 P hP, hμ] with ω h1 h2
  exact ⟨h1.1, fun x r => finite_passageTime_le_of_tendsto μ ω h2 x r, h1.2⟩

end AhlbergHoffman.A2
