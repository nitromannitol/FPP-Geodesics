/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.WeakLimit.FiniteArrowPath

/-!
# Finite-target arrows follow a whole finite geodesic

At every vertex before the endpoint, a tight finite-target arrow is the first edge of the unique
geodesic suffix. Induction therefore identifies the generated arrow path with the unique finite
geodesic up to its endpoint.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.Ideal

open AhlbergHoffman.Planar

/-- The finite-target arrow path agrees with the unique finite geodesic through its endpoint. -/
theorem finiteTargetArrowPath_eq_geodesic {ω : Config} (hω : IsMetricConfig ω)
    {x t : WeakVertex} (p : grid.Walk x t) (hp : IsGeodesic ω p) (i : ℕ)
    (hi : i ≤ p.length) :
    arrowPath (fun u => finiteTargetDisplacement ω u t) x i = p.getVert i := by
  have hpPath : p.IsPath := Glue.isPath_of_isGeodesic hω.1 hp
  have hmain : ∀ i ≤ p.length,
      arrowPath (fun u => finiteTargetDisplacement ω u t) x i = p.getVert i := by
    intro i hi
    induction i with
    | zero =>
        simp [AhlbergHoffman.A2.arrowPath_zero, p.getVert_zero]
    | succ i ih =>
        have hilt : i < p.length := by omega
        have hne : p.getVert i ≠ t := by
          intro he
          have hend := hpPath.getVert_eq_end_iff (by omega : i ≤ p.length)
          exact (by omega : i ≠ p.length) (hend.mp he)
        have hk : finiteTargetTight ω (p.getVert i) t
            (finiteTargetDirection ω (p.getVert i) t) :=
          finiteTargetDirection_tight_of_ne hω hne
        have hfirst := finiteTargetStep_eq_uniqueGeodesic_firstStep hω hk
          (p.drop i) (R418.Trap.isGeodesic_drop hp i)
        have hstep : p.getVert i + unitVec (finiteTargetDirection ω (p.getVert i) t) =
            p.getVert (i + 1) := by
          rw [← SimpleGraph.Walk.drop_getVert p i 1]
          exact hfirst.symm
        rw [AhlbergHoffman.A2.arrowPath_succ, ih (by omega)]
        simpa only [finiteTargetDisplacement] using hstep
  exact hmain i hi

end AhlbergHoffman.A2.PartB.Ideal
