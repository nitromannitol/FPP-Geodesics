/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Strip
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Prescribed.Core.Staircase
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.Infra.Planar.Line
public import AhlbergHoffman.Infra.Planar.Lattice
public import AhlbergHoffman.R418.Trap.Walk
public import AhlbergHoffman.A2.Prescribed.Obligations.Terminal.PrefixLimitNonemptyAux

/-!
# `D_x(U)` is nonempty
Part III, Section 2 ("compactness of the finite step alphabet and escape of the targets give a nonempty set of rays").
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **`D_x(U)` is nonempty** (Part III, Section 2). On a metric configuration, for a nonempty compact set
`U` of unit directions and every root `x`, the set of subsequential prefix limits of the geodesics from `x` to terminals
`z → U` is nonempty. -/
theorem prefixLimitSet_nonempty (ω : Config) (hω : IsMetricConfig ω) (U : Set Plane) (_hUc : IsCompact U)
    (hUne : U.Nonempty) (hU1 : ∀ u ∈ U, ‖u‖ = 1) (x : ℤ × ℤ) : (prefixLimitSet ω x U).Nonempty := by
  classical
  -- a terminal `z j` in every tail, and the geodesic walk `p j` from `x` to it
  choose z hz using fun j : ℕ => prefixLimitAux_terminalTail_nonempty hUne hU1 j
  choose p hp using fun j : ℕ => (hω.2.2 x (z j)).exists
  -- the vertex sequences of the walks lie in the compact box of paths from `x`
  have hpath : ∀ j, (fun i => (p j).getVert i) ∈ R418.Trap.pathBox x := fun j =>
    R418.Trap.getVert_mem_pathBox (p j)
  obtain ⟨g, -, hg⟩ := (R418.Trap.isCompact_pathBox x).exists_mapClusterPt_of_frequently
    (l := atTop) (f := fun j i => (p j).getVert i) (Filter.Eventually.of_forall hpath).frequently
  refine ⟨g, mem_prefixLimitSet_iff.2 fun m j => ?_⟩
  have hagree := R418.Trap.frequently_agree_of_mapClusterPt hg m
  have hlate : ∀ᶠ j' in atTop, j ≤ j' ∧ m < (p j').length := by
    filter_upwards [eventually_ge_atTop (j + m + (x.1.natAbs + x.2.natAbs))] with j' hj'
    have h := prefixLimitAux_length_gt (hz j') (p j')
    have h1 : |x.1| = (x.1.natAbs : ℤ) := Int.abs_eq_natAbs x.1
    have h2 : |x.2| = (x.2.natAbs : ℤ) := Int.abs_eq_natAbs x.2
    refine ⟨by omega, ?_⟩
    have : (m : ℤ) < (p j').length := by omega
    exact_mod_cast this
  obtain ⟨j', hj'agree, hjj', hlen⟩ := (hagree.and_eventually hlate).exists
  exact ⟨z j', terminalTail_succ_subset hjj' (hz j'), p j', hp j', hlen, hj'agree⟩

end AhlbergHoffman.A2.Prescribed
