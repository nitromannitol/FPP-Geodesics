/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Deductions.Basic
public import AhlbergHoffman.R418.Deductions.Rays
public import AhlbergHoffman.R418.Deductions.Midpoint
public import AhlbergHoffman.R418.Deductions.AH

/-!
# The five deductions and the Ahlberg–Hoffman corollaries

Root of `AhlbergHoffman/R418/Deductions/`. Each theorem below has the statement (the type, up to
binder names) of the theorem of the same name in the main statements; the modules
`AhlbergHoffman/Providers/*` re-export them with the binder names of those statements.

* the midpoint problem: `Deductions.midpoint_problem` (`Deductions.Midpoint`);
* `Deductions.no_disjoint_rays_no_bigeodesic`, `Deductions.card_rays`,
  `Deductions.all_rays_linear`, `Deductions.realized_eq` and `Deductions.unique_at_support`
  (`Deductions.Rays`);
* Theorems 2.2, 2.4 and 2.6 of Ahlberg and Hoffman: `Deductions.ah_2_2`, `Deductions.ah_2_4`,
  `Deductions.ah_2_6` (`Deductions.AH`), from the theorems above.

The smoothness premise is the theorem `differentiableAt_shapeNorm`; positive weights and
unique geodesics are the theorem `ae_pos_and_existsUnique_geodesic`; the norm of the
statements without a norm is supplied by the theorem `exists_isShapeNorm`. The statements
with a norm take any `μ` with `IsShapeNorm P μ` and use it directly, so no identification through
`isShapeNorm_unique` is needed.
-/
