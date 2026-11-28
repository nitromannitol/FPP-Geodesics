/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Shield.Region
public import AhlbergHoffman.R418.Shield.Core
public import AhlbergHoffman.R418.Shield.Energy
public import AhlbergHoffman.R418.Shield.Main
public import AhlbergHoffman.R418.Shield.Cheap

/-!
# A protected ray

The modules of `AhlbergHoffman.R418.Shield`:

* `Shield.Region`: the corridor line formed by two disjoint rays from the base line and the base
  interval, and its sides;
* `Shield.Core`: the deterministic barrier argument (`Shield.protected_of_barrier`);
* `Shield.Energy`: raising finitely many weights (`Shield.finite_energy`);
* `Shield.Main`: the recorded geometry, protection after raising, and `Shield.exists_protected`;
* `Shield.Cheap`: the cheap boundary competitor for bounded and unbounded laws
  (`Shield.exists_cheap`).
-/
