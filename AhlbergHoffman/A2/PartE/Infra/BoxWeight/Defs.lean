/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.Statements.Config

/-!
# The total weight of the edges of a box

`edgeBoxWeight R ω = W_{K_R}(ω)`, the sum of the weights of the edges of the box `K_R = [-R, R]²`
(used in the proof that the corner end intervals are empty).
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartE

/-- `W_{K_R}(ω)`: the total weight of the edges of the box `K_R`. -/
noncomputable def edgeBoxWeight (R : ℕ) (ω : Config) : ℝ :=
  ∑ᶠ e ∈ {e : Edge | PartB.IsBoxEdge R e}, (ω e : ℝ)

end AhlbergHoffman.A2.PartE
