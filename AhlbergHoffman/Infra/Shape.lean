/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Infra.Shape.Unique
public import AhlbergHoffman.Infra.Shape.Radial
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Infra.Shape.Bypass
public import AhlbergHoffman.Infra.Shape.Moments
public import AhlbergHoffman.Infra.Shape.Norm
public import AhlbergHoffman.Infra.Shape.Good
public import AhlbergHoffman.Infra.Shape.Local
public import AhlbergHoffman.Infra.Shape.Lattice
public import AhlbergHoffman.Infra.Shape.Theorem

/-!
# The shape theorem under A1

* `Shape/Unique`: uniqueness of the shape-theorem norm.
* `Shape/Radial`: passage-time triangle inequality, symmetry, measurability, lattice shifts, and
  the radial limits `T(0, n z) / n → ⨅ n, E T(0, (n + 1) z) / (n + 1)` from Kingman's theorem,
  given the integrability of `T(0, z)`.
* `Shape/Cylinder`: events on sets of edges and their independence; walk costs; strips of rows.
* `Shape/Bypass`: four edge-disjoint walks between neighbours and the second moment of the
  cheapest of them under A1.
* `Shape/Moments`: edge costs, segment sums, integrability of passage times.
* `Shape/Norm`: the time constant is a norm; radial limits `T(0, n z) / n → μ(z)`.
* `Shape/Good`: row-good and column-good configurations, likely for a large rate.
* `Shape/Local`: the local cost of reaching a row-good vertex and its second moment.
* `Shape/Lattice`: Borel–Cantelli over the lattice; dense good times along a ray.
* `Shape/Theorem`: the shape theorem `exists_isShapeNorm`.
-/
