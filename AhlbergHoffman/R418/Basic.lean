/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Basic.Extension
public import AhlbergHoffman.R418.Basic.Cocycle
public import AhlbergHoffman.R418.Basic.Family
public import AhlbergHoffman.R418.Basic.Directed
public import AhlbergHoffman.R418.Basic.Modification
public import AhlbergHoffman.R418.Basic.Plane

/-!
# The shared API of `R418`

Definitions used by every later part of `R418`:

* `Basic.Extension`: stationary extensions `IsStationaryExtension P Q τ π` of the environment and
  the lattice action `envAct` on configurations;
* `Basic.Cocycle`: dominated additive covariant cocycles `IsDominatedCocycle Q τ π b` and the
  asymptotics `AsympLinearTo f ρ`;
* `Basic.Family`: covariant and coalescing families of rays (`IsCovariantRayFamily`,
  `IsCoalescingRayFamily`, `Coalesce`) and forward paths of successor maps;
* `Basic.Directed`: paths and target sequences directed in a set of directions (`IsDirectedIn`,
  `directedRays`);
* `Basic.Plane`: arithmetic of `toPlane` and sublinear error bounds;
* `Basic.Modification`: almost everywhere covariant families and cocycles have everywhere covariant
  measurable modifications.
-/
