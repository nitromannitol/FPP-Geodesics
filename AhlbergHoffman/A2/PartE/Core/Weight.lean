/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.HEdge
public import AhlbergHoffman.Statements.VEdge
public import AhlbergHoffman.Infra.Shape.Lattice

/-!
# The box weight `W_{K_R}`

Definition of `W_{K_R}`, used in the contour bigeodesic theorem.

* `boxWeight ω R` — `W_{K_R}(ω) := ∑_{e ∈ E(K_R)} ω_e`, the total weight of the edges of the box
  `K_R = [-R, R]² ∩ ℤ²`, where `E(K_R)` is the set of nearest-neighbour edges with both endpoints in
  `K_R`: the horizontal edges `{x, x + (1, 0)}` and the vertical edges `{x, x + (0, 1)}` with `x` and the
  second endpoint in `K_R`.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartE

/-- `W_{K_R}(ω) = ∑_{e ∈ E(K_R)} ω_e`: the total weight of the edges of the box
`K_R = [-R, R]² ∩ ℤ²` (`Shape.box R`); the horizontal edge `{x, x + (1, 0)}` and the vertical edge
`{x, x + (0, 1)}` belong to `E(K_R)` exactly when both endpoints lie in `K_R`. -/
noncomputable def boxWeight (ω : Config) (R : ℕ) : ℝ :=
  ∑ x ∈ Shape.box R, ((if x + (1, 0) ∈ Shape.box R then (ω (hEdge x) : ℝ) else 0) +
    (if x + (0, 1) ∈ Shape.box R then (ω (vEdge x) : ℝ) else 0))

end AhlbergHoffman.A2.PartE
