/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.FavorHalf
public import AhlbergHoffman.A2.PartB.IdealAux.SectorOrder

/-!
# The two favorable-root premises of the ideal-cut assembly

The measurability `hFavM` and the half bound `hhalf` of the assembly, from the same hypotheses
as the assembly: the rooted infimum output `hsel`, the reference facts, covariance of `G` and a
canonical exterior family.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartB.Ideal

/-- The premise `hFavM` of the ideal-cut assembly. -/
theorem hFavM_of_canonical (β : Bool) {P : Measure Config}
    {FE G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {rE : Plane →L[ℝ] ℝ}
    (hEx : IsCanonicalFamily P FE rE) (hG : Measurable G) (x y : ℤ × ℤ) :
    MeasurableSet {ω | FavorableRel β FE G ω x y} :=
  measurableSet_favorableRel β hEx.1.1 hG x y

end AhlbergHoffman.A2.PartB.Ideal
