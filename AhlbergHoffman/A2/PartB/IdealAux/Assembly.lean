/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.Assembly.Sector

/-!
# Conditional assembly of the ideal cut (`exists_ideal_cut`)

The conclusion of the ideal cut for a family `G` built from the rooted infima, from: the merged
rooted infimum output (`exists_measurable_sector_infima`), covariance and compatibility of `G`, the bit,
the deterministic direction set `K`, the favorable-root comparison and its square average bound,
the merged stationary calibrated weak limit (`exists_stationary_limit_retaining`), and the
conclusions of the stationary cocycle lemma (all three statements) and the contact sector lemma (premises identical to those conclusions).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AhlbergHoffman.A2.PartB.Ideal

/-- The favorable relation of the bracketing step (plan item 4). -/
def FavorableRel (β : Bool) (FE : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (ω : Config) (x y : ℤ × ℤ) : Prop :=
  if β then
    Coalesce (G ω y) (G ω x) ∨ EndsCCW (FE ω 0) (G ω y) (G ω x)
  else
    Coalesce (G ω y) (G ω x) ∨ EndsCCW (FE ω 0) (G ω x) (G ω y)

end AhlbergHoffman.A2.PartB.Ideal
