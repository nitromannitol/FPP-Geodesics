/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Obligations.Inputs.UniqueGeodesics

/-!
# Provider of positivity and uniqueness of geodesics (Part I, Section 9)
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Ordinary.Main

/-- Provider of `AhlbergHoffman.ae_pos_and_existsUnique_geodesic` (Part I, Section 9). -/
theorem ae_pos_and_existsUnique_geodesic (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA1 P) :
    ∀ᵐ ω ∂P, (∀ e, 0 < ω e) ∧ ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p :=
  ae_forall_pos_and_existsUnique_isGeodesic P hP

end AhlbergHoffman.Ordinary.Main
