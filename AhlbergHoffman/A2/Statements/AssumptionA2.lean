/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.TranslationErgodic
public import AhlbergHoffman.A2.Statements.LatticeSymmetric
public import AhlbergHoffman.A2.Statements.MomentTwoPlus
public import AhlbergHoffman.A2.Statements.ShapeBounded
public import AhlbergHoffman.A2.Statements.NoTies
public import AhlbergHoffman.A2.Statements.UpwardFiniteEnergy
public import AhlbergHoffman.A2.Statements.GeodesicLength
public import AhlbergHoffman.A2.Statements.DownwardFiniteEnergy

/-!
# Assumption A2

A2 statement-surface definition (D5). Source: AH-tex 375 and 382–412; A2-tex 85–117. See
`docs/A2-SHAPE-SURFACE.md` for the reading of every clause.

One field per clause of AH's A2: full-group ergodicity (with translation invariance, AH-tex 375 and
382), (i) lattice symmetry, (ii) a moment of order `2 + ε`, (iii) bounded limit shape, (iv) no ties
between simple paths, (v) upward finite energy, (vi) linear length of geodesics in boxes, (vii)
downward finite energy and heavy edges along geodesics (with common constants). As in the A1
surface (`AssumptionA1`), the theorems take `[IsProbabilityMeasure P]` separately.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

/-- **Assumption A2** of Ahlberg–Hoffman (AH-tex 382–412), one field per clause. -/
structure AssumptionA2 (P : Measure Config) : Prop where
  /-- Translation invariance and ergodicity for the full group `ℤ²` (AH-tex 375, 382). -/
  ergodic : IsTranslationErgodic P
  /-- (i) `P` has all the symmetries of `ℤ²` (AH-tex 384). -/
  symmetric : IsLatticeSymmetric P
  /-- (ii) `E[ω_e^{2+ε}] < ∞` for some `ε > 0` (AH-tex 385). -/
  moment : HasMomentTwoPlus P
  /-- (iii) the asymptotic shape is bounded (AH-tex 386). -/
  shapeBounded : IsShapeBounded P
  /-- (iv) distinct paths do not tie (AH-tex 387–390). -/
  noTies : HasNoTies P
  /-- (v) upward finite energy (AH-tex 391–394). -/
  upwardFiniteEnergy : HasUpwardFiniteEnergy P
  /-- (vi) geodesics in `[-n, n]²` have at most `L n` edges, with probability `1 - o(1)`
  (AH-tex 395–398). -/
  linearGeodesicLength : HasLinearGeodesicLength P
  /-- (vii) uniform downward finite energy and heavy edges along geodesics (AH-tex 399–411). -/
  downwardFiniteEnergy : HasDownwardFiniteEnergy P

end AhlbergHoffman.A2
