/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

import AhlbergHoffman.Statements.Main.MidpointProblem
import AhlbergHoffman.Statements.Main.NoDisjointRaysNoBigeodesic
import AhlbergHoffman.Statements.Main.CardRays
import AhlbergHoffman.Statements.Main.AllRaysLinear
import AhlbergHoffman.Statements.Main.RealizedEq
import AhlbergHoffman.Statements.Main.UniqueAtSupport
import AhlbergHoffman.Statements.Main.Ah22
import AhlbergHoffman.Statements.Main.Ah24
import AhlbergHoffman.Statements.Main.Ah26
import AhlbergHoffman.Statements.Main.ExistsIsShapeNorm
import AhlbergHoffman.Statements.Main.ExistsIsShapeNormOfAtomLtHalf
import AhlbergHoffman.Statements.Main.DifferentiableAtShapeNorm
import AhlbergHoffman.Statements.Main.DifferentiableAtShapeNormOfAtomLtHalf
import AhlbergHoffman.Statements.Main.ShapeNormSphereC1OfAtomLtHalf
import AhlbergHoffman.Statements.Main.AePosAndExistsUniqueGeodesic
import AhlbergHoffman.Statements.Main.IsShapeNormUnique
import AhlbergHoffman.Strict.Statements.Interfaces.AssumptionA1OfNoAtomsMoment
import AhlbergHoffman.Strict.Statements.Interfaces.RoadInfimumPos
import AhlbergHoffman.Strict.Statements.Interfaces.RoadInfimumUpper
import AhlbergHoffman.Strict.Statements.Main.Contraction
import AhlbergHoffman.Strict.Statements.Main.ExistsIsShapeNorm
import AhlbergHoffman.Strict.Statements.Main.StrictConvexOfContraction
import AhlbergHoffman.Strict.Statements.Main.StrictConvexShapeNorm
import AhlbergHoffman.Strict.Statements.Main.StrictConvexShapeNormOfNoAtoms
import AhlbergHoffman.Strict.Statements.Percolation.HalfLeBondCriticalProb
import AhlbergHoffman.Strict.Statements.Percolation.LongPathsCheap
import AhlbergHoffman.Strict.Statements.Percolation.LongPathsClosedEdges
import AhlbergHoffman.Strict.Statements.Percolation.LongPathsHighEdges
import AhlbergHoffman.Strict.Statements.Percolation.SubcriticalRadius
import AhlbergHoffman.Bigeo.Surface.Main.NoBigeodesic
import AhlbergHoffman.A2.Surface.Main.MidpointDecay
import AhlbergHoffman.A2.Surface.Main.ChordIntersection
import AhlbergHoffman.A2.Surface.Main.LineWindowIntersection
import AhlbergHoffman.A2.Surface.Main.LineIntersectionOfLowerBound
import AhlbergHoffman.A2.Surface.Main.LineIntersectionInProbability
import AhlbergHoffman.A2.Surface.Main.SlopeSetCompact
import AhlbergHoffman.A2.Surface.Main.SlopeBijection
import AhlbergHoffman.A2.Surface.Main.SlopeSetSupports
import AhlbergHoffman.A2.Surface.Main.CyclicOrder
import AhlbergHoffman.A2.Surface.Main.MonotoneLimit
import AhlbergHoffman.A2.Surface.Main.GapStructure
import AhlbergHoffman.A2.Surface.Main.RealizedSlopes
import AhlbergHoffman.A2.Surface.Main.FixedSlopeUniqueness
import AhlbergHoffman.A2.Surface.Main.FixedDirection
import AhlbergHoffman.A2.Surface.Main.CardRaysUncountable
import AhlbergHoffman.A2.Surface.Main.CardRaysCountable
import AhlbergHoffman.A2.Extension.Surface.RealizedSlopesEqSlopeSet
import AhlbergHoffman.A2.Extension.Surface.CardRaysConstant
import AhlbergHoffman.A2.Extension.Surface.GapEndIntervalsEmpty
import AhlbergHoffman.A2.Extension.Surface.AllRaysBusemannLinear
import AhlbergHoffman.A2.Extension.Surface.NoBigeodesicA2
import AhlbergHoffman.R418.Allrays.Main
import AhlbergHoffman.R418.Deductions.Basic
import AhlbergHoffman.Ordinary.Obligations.Differences.RaysLinear
import AhlbergHoffman.Ordinary.Obligations.Differences.Realization
import AhlbergHoffman.Ordinary.Obligations.SingleDecrease.PrescribedFamily
import AhlbergHoffman.A2.Statements.Main.ShapeTheorem

/-!
# Axioms of the main results

Prints the axioms of the main theorems. `scripts/check-axioms.py` runs this file with
`lake env lean` and checks that every theorem depends only on `propext`, `Classical.choice` and
`Quot.sound`.

The theorems of the comparator challenges are not printed here, because the challenges of one
assumption share a namespace and cannot be imported together. Lean's comparator checks their axioms
(`scripts/verify-comparators.sh`).
-/

-- Under A1: the theorems of Ahlberg and Hoffman, the shape theorem and the differentiability of the limit shape
#print axioms AhlbergHoffman.midpoint_problem
#print axioms AhlbergHoffman.no_disjoint_rays_no_bigeodesic
#print axioms AhlbergHoffman.card_rays
#print axioms AhlbergHoffman.all_rays_linear
#print axioms AhlbergHoffman.realized_eq
#print axioms AhlbergHoffman.unique_at_support
#print axioms AhlbergHoffman.ah_2_2
#print axioms AhlbergHoffman.ah_2_4
#print axioms AhlbergHoffman.ah_2_6
#print axioms AhlbergHoffman.exists_isShapeNorm
#print axioms AhlbergHoffman.exists_isShapeNorm_of_atom_lt_half
#print axioms AhlbergHoffman.differentiableAt_shapeNorm
#print axioms AhlbergHoffman.differentiableAt_shapeNorm_of_atom_lt_half
#print axioms AhlbergHoffman.shapeNorm_sphere_regularC1Curve_of_atom_lt_half
#print axioms AhlbergHoffman.ae_pos_and_existsUnique_geodesic
#print axioms AhlbergHoffman.isShapeNorm_unique

-- Strict convexity of the limit shape and its percolation inputs
#print axioms AhlbergHoffman.Strict.assumptionA1_of_noAtoms_moment
#print axioms AhlbergHoffman.Strict.le_roadInfimum
#print axioms AhlbergHoffman.Strict.roadInfimum_nonneg_le
#print axioms AhlbergHoffman.Strict.contraction_property
#print axioms AhlbergHoffman.Strict.exists_isShapeNorm
#print axioms AhlbergHoffman.Strict.strictConvex_of_contraction
#print axioms AhlbergHoffman.Strict.strictConvex_shapeNorm
#print axioms AhlbergHoffman.Strict.strictConvex_shapeNorm_of_noAtoms
#print axioms AhlbergHoffman.Strict.half_le_bondCriticalProb
#print axioms AhlbergHoffman.Strict.measure_longPaths_cheap_le
#print axioms AhlbergHoffman.Strict.measure_longPaths_fewClosed_le
#print axioms AhlbergHoffman.Strict.measure_longPaths_fewHigh_le
#print axioms AhlbergHoffman.Strict.measure_clusterRadius_ge_le

-- No bigeodesics under A1
#print axioms AhlbergHoffman.Bigeo.no_bigeodesic

-- Under A2: the theorems of Ahlberg and Hoffman, and no bigeodesics
#print axioms AhlbergHoffman.A2.midpoint_decay
#print axioms AhlbergHoffman.A2.geodesic_chord_intersection
#print axioms AhlbergHoffman.A2.geodesic_line_window_intersection
#print axioms AhlbergHoffman.A2.geodesic_line_intersection_of_lowerBound
#print axioms AhlbergHoffman.A2.geodesic_line_intersection_tendsto_probability
#print axioms AhlbergHoffman.A2.slopeSet_subset_isCompact_symmetric
#print axioms AhlbergHoffman.A2.coalescingFamily_slope_bijection
#print axioms AhlbergHoffman.A2.slopeSet_supports_and_gaps
#print axioms AhlbergHoffman.A2.canonicalFamily_cyclic_order
#print axioms AhlbergHoffman.A2.canonicalFamily_monotone_limit
#print axioms AhlbergHoffman.A2.gap_direction_profile
#print axioms AhlbergHoffman.A2.realized_slopes
#print axioms AhlbergHoffman.A2.fixed_slope_uniqueness
#print axioms AhlbergHoffman.A2.fixed_direction_coalescence
#print axioms AhlbergHoffman.A2.card_rays_of_not_countable
#print axioms AhlbergHoffman.A2.card_rays_of_countable
#print axioms AhlbergHoffman.A2.realized_slopes_eq_slopeSet
#print axioms AhlbergHoffman.A2.exists_card_rays_eq
#print axioms AhlbergHoffman.A2.gap_end_intervals_empty
#print axioms AhlbergHoffman.A2.all_rays_busemann_linear
#print axioms AhlbergHoffman.A2.no_bigeodesic_a2

-- Other theorems named in the README
#print axioms AhlbergHoffman.R418.Allrays.allrays
#print axioms AhlbergHoffman.R418.Deductions.smooth
#print axioms AhlbergHoffman.R418.Deductions.eq_of_busemannLinearTo
#print axioms AhlbergHoffman.A2.exists_isShapeNorm_of_assumptionA2
#print axioms AhlbergHoffman.Ordinary.ae_busemannLinearTo_of_injective_ray
#print axioms AhlbergHoffman.Ordinary.ae_exists_injective_ray_busemannLinearTo
#print axioms AhlbergHoffman.Ordinary.ae_prescribed_coalescing_family
