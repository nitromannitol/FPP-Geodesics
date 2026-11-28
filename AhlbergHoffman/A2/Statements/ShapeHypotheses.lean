/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2

/-!
# The hypotheses of the shape theorems

The proof of the shape theorem under A2 uses from A2 only ergodicity, (ii), (iii) and (iv).

`ShapeHypotheses P` holds ergodicity, (ii) and (iii): exactly what the shape theorem and the
moving-root estimates use. The no-ties clause (iv) is a separate hypothesis of the theorems that
need it (atomless weights and unique geodesics). `AssumptionA2.toShapeHypotheses` shows that A2
gives these hypotheses, so a theorem stated under them is at least as strong as its A2 form.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2

/-- **The shape hypotheses** (D6): full-group ergodicity, A2 (ii) and A2 (iii). -/
structure ShapeHypotheses (P : Measure Config) : Prop where
  /-- Translation invariance and full-group ergodicity. -/
  ergodic : IsTranslationErgodic P
  /-- A2 (ii). -/
  moment : HasMomentTwoPlus P
  /-- A2 (iii). -/
  shapeBounded : IsShapeBounded P

/-- A2 gives the shape hypotheses. -/
theorem AssumptionA2.toShapeHypotheses {P : Measure Config} (h : AssumptionA2 P) :
    ShapeHypotheses P :=
  ⟨h.ergodic, h.moment, h.shapeBounded⟩

end AhlbergHoffman.A2
