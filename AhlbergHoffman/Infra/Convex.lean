/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.Infra.Convex.Circle
public import AhlbergHoffman.Infra.Convex.Smooth
public import AhlbergHoffman.Infra.Convex.Chart
public import AhlbergHoffman.Infra.Convex.Symmetry
public import AhlbergHoffman.Infra.Convex.Countable
public import AhlbergHoffman.Infra.Convex.Ray

/-!
# Planar convex geometry of a norm

For a norm `μ` on `EuclideanSpace ℝ (Fin 2)`:

* `Convex/Basic`: supporting functionals (`IsSupporting`, `IsTangent`, `contactArc`), comparison with the
  Euclidean norm, upper semicontinuity of contact arcs;
* `Convex/Circle`: the supporting functionals form a compact set homeomorphic to the circle;
* `Convex/Smooth`: unique supporting functional at `x ≠ 0` iff `μ` is differentiable at `x`,
  tangency, continuity of supports, disjointness of contact arcs;
* `Convex/Chart`: the order of contact arcs in a half-plane chart and supports approaching a given
  one from either side (the geometry lemma of `R418`);
* `Convex/Symmetry`: under quarter-turn invariance, contact arcs lie in coordinate half-planes;
* `Convex/Countable`: countably many supporting functionals have nontrivial contact arcs;
* `Convex/Ray`: supporting functionals from linear asymptotics (the ray lemma of `R418`).
-/
