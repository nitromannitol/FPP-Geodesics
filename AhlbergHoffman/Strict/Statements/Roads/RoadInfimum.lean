-- FROZEN_ANCHOR_PREFIX_BEGIN
/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Statements.Roads.AdmissibleRoad
public import AhlbergHoffman.Strict.Statements.Roads.RoadGeometry
public import Mathlib.Data.EReal.Operations

/-!
# `roadInfimum`

Author-approved statement surface (S2); theorem goals remain unproved.
Source: proof.md:272-276; R415 roads-and-gauges.tex:179-223.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology Classical

namespace AhlbergHoffman.Strict

/-- The source infimum of common signed period means, in original cost units.
An empty class has infimum `⊤`; no real-valued empty-infimum convention is used. -/
noncomputable def roadInfimum (P : Measure Config) [IsProbabilityMeasure P] {μ : PlaneNorm} (f : FlatFace μ)
    (g : RoadGeometry f) (n : ℕ+) : EReal :=
  let v := g.frame.symm (Pi.single 0 1)
  let w := g.frame.symm (Pi.single 1 1)
  let A := v + (g.s : ℝ) • w
  let B := w + (g.s : ℝ) • v
  sInf {β : EReal | ∃ U : PrivateField,
    ∃ RA : AdmissibleRoad P n g.frame A ((g.s : ℝ) / 1000) U,
    ∃ RB : AdmissibleRoad P n g.frame B ((g.s : ℝ) / 1000) U,
      letI := U.sampleMeasurable
      let mean := fun R : Config × (U.Index → U.Sample) → ParametrizedWalk =>
        ∫ q, roadPeriodCost q.1 (R q) 0 -
          f.h (walkPoint (R q) (cutParameter (R q) 1) -
            walkPoint (R q) (cutParameter (R q) 0)) ∂(P.prod (Measure.infinitePi U.law))
      β = (max (mean RA.rule) (mean RB.rule) : ℝ)}
-- FROZEN_ANCHOR_SUFFIX_BEGIN
end AhlbergHoffman.Strict
-- FROZEN_ANCHOR_SUFFIX_END
