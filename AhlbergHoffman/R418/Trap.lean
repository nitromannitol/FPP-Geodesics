/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Trap.Walk
public import AhlbergHoffman.R418.Trap.Side
public import AhlbergHoffman.R418.Trap.Compact
public import AhlbergHoffman.R418.Trap.Order
public import AhlbergHoffman.R418.Trap.Shift
public import AhlbergHoffman.R418.Trap.Measurable

/-!
# The `trap` lemma: sector trapping and compactness

Root of `AhlbergHoffman/R418/Trap/`. On the regular event `Trap.Regular` (barrier rays at every
root, unique geodesics, positive weights), for a frame `F` whose half-plane contains `S_ρ`:

* (a) `Trap.mem_directedRays_of_mapClusterPt`: local limits of `Geo(x, zₙ)` for targets directed in
  `S_ρ` are rays directed in `S_ρ`;
* (b) `Trap.isCompact_directedRays`: `𝒯_x(S_ρ)` is compact (nonempty by `Trap.Regular.ray`);
* (c) `Trap.Below` is a strict total order on `𝒯_x(S_ρ)` (`Trap.below_total`); the upper extreme
  `Trap.upper` (`Trap.isTop_upper`) is covariant (`Trap.upper_envAct`) and measurable for the
  completed field (`Trap.aemeasurable_upper`); the lower extreme is the upper extreme of the
  flipped frame (`Trap.flip_below_iff`);
* (d) `Trap.tendsto_of_isTop`: finite geodesics to targets above the upper extreme and below an
  exterior barrier converge to it.
-/
