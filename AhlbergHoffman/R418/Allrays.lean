/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Allrays.Setup
public import AhlbergHoffman.R418.Allrays.Between
public import AhlbergHoffman.R418.Allrays.Linear
public import AhlbergHoffman.R418.Allrays.Core
public import AhlbergHoffman.R418.Allrays.Origin
public import AhlbergHoffman.R418.Allrays.Main

/-!
# Theorem `allrays`: all rays and all supports

Root of `AhlbergHoffman/R418/Allrays/`: the reference family (`Allrays.exists_family`), planar
facts on trapped rays and the prefix sandwich (`Allrays.inSector_of_mem_dir`,
`Allrays.weak_between`, `Allrays.false_of_sides`), slopes at singleton arcs
(`Allrays.linear_of_between`), the pathwise argument at the origin (`Allrays.linear_of_env`,
`Allrays.realized_of_env`), and the theorem `allrays` (`Allrays.allrays`).
-/
